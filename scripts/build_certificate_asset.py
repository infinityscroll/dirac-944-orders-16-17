#!/usr/bin/env python3
"""Build the deterministic certificate release asset.

The archive has sorted members and fixed metadata (uid/gid/mtime/mode), then
uses a single-threaded fixed-level Zstandard frame. Before archiving, every
artifact is checked against cases.json and unexpected files are rejected.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import tarfile
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        while block := stream.read(1024 * 1024):
            digest.update(block)
    return digest.hexdigest()


def expected_files() -> dict[str, str]:
    cases = json.loads((ROOT / "cases.json").read_text())["cases"]
    expected: dict[str, str] = {}
    for case in cases:
        entries = (
            (case["base_cnf"], case.get("base_sha256", case["cnf_sha256"])),
            (case["proof_cnf"], case["cnf_sha256"]),
            (case["drat"], case["drat_sha256"]),
            (case["lrat"], case["lrat_sha256"]),
        )
        for relative, digest in entries:
            if not relative.startswith("certificates/"):
                raise ValueError(f"artifact outside certificates/: {relative}")
            previous = expected.setdefault(relative, digest)
            if previous != digest:
                raise ValueError(f"conflicting hashes for {relative}")
    return expected


def normalized_info(name: str, size: int, directory: bool = False) -> tarfile.TarInfo:
    info = tarfile.TarInfo(name)
    info.type = tarfile.DIRTYPE if directory else tarfile.REGTYPE
    info.size = 0 if directory else size
    info.mode = 0o755 if directory else 0o644
    info.uid = 0
    info.gid = 0
    info.uname = ""
    info.gname = ""
    info.mtime = 0
    return info


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--output",
        type=Path,
        required=True,
        help="output .tar.zst path (kept outside the Git checkout)",
    )
    parser.add_argument("--zstd", default="zstd", help="Zstandard executable")
    args = parser.parse_args()

    expected = expected_files()
    actual = {
        path.relative_to(ROOT).as_posix()
        for path in (ROOT / "certificates").iterdir()
        if path.is_file()
    }
    if actual != set(expected):
        missing = sorted(set(expected) - actual)
        extra = sorted(actual - set(expected))
        raise ValueError(f"certificate set mismatch: missing={missing}, extra={extra}")

    for relative, wanted in sorted(expected.items()):
        got = sha256(ROOT / relative)
        if got != wanted:
            raise ValueError(f"SHA-256 mismatch for {relative}: {got} != {wanted}")

    output = args.output.resolve()
    output.parent.mkdir(parents=True, exist_ok=True)
    command = [args.zstd, "-10", "-T1", "--no-progress", "-c"]
    try:
        with output.open("wb") as compressed:
            process = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=compressed)
            if process.stdin is None:
                raise RuntimeError("could not open compressor input")
            with tarfile.open(
                fileobj=process.stdin, mode="w|", format=tarfile.USTAR_FORMAT
            ) as archive:
                archive.addfile(normalized_info("certificates", 0, directory=True))
                for relative in sorted(expected):
                    path = ROOT / relative
                    info = normalized_info(relative, path.stat().st_size)
                    with path.open("rb") as stream:
                        archive.addfile(info, stream)
            process.stdin.close()
            return_code = process.wait()
        if return_code != 0:
            raise RuntimeError(f"zstd exited with status {return_code}")
    except BaseException:
        output.unlink(missing_ok=True)
        raise

    print(f"asset={output}")
    print(f"files={len(expected)}")
    print(f"bytes={output.stat().st_size}")
    print(f"sha256={sha256(output)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

