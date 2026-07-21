# Certified exclusions for the 6-regular case of Dirac's problem

## Theorem

There is no simple 6-regular `(4,1)`-graph on 16 or 17 vertices.

Here `(4,1)` means that a graph `G` satisfies

```text
chi(G)   = 4,
chi(G-v) = 3  for every vertex v, and
chi(G-e) = 4  for every edge e.
```

This is a computer-assisted exclusion of exactly orders 16 and 17. It does
not decide whether a 6-regular `(4,1)`-graph exists at a larger order, and it
does not settle the full `k=4` problem. Combined with the separate census at
orders at most 15 in [Ferudun, arXiv:2606.18462](https://arxiv.org/abs/2606.18462),
it raises the lower bound for the 6-regular subproblem to 18 vertices.

The original problem is [Erdős problem #944](https://www.erdosproblems.com/944).

## Reduction to eleven finite cases

Fix a vertex `r` and a proper 3-colouring of `G-r`. If a colour occurred on
only one neighbour `u` of `r`, then after deleting `ru` one could give `r`
that colour, contradicting `chi(G-ru)=4`. Every colour therefore occurs at
least twice on `N(r)`, and 6-regularity makes the split exactly `2+2+2`.

Let the sorted colour-class sizes in `G-r` be `a >= b >= c`. Each class is
independent, contains two neighbours of `r`, and `a+b+c=n-1`. Degree sums give

```text
e(A,B) = 3n - 4 - 6c,
e(A,C) = 3n - 4 - 6b,
e(B,C) = 3n - 4 - 6a.
```

The feasible sorted triples are exactly:

| order | root colour-class sizes |
|---:|---|
| 16 | `(7,6,2)`, `(7,5,3)`, `(7,4,4)`, `(6,6,3)`, `(6,5,4)`, `(5,5,5)` |
| 17 | `(7,7,2)`, `(7,6,3)`, `(7,5,4)`, `(6,6,4)`, `(6,5,5)` |

Vertex and colour relabelling allow the root, its six neighbours, and these
ordered classes to be fixed. Thus the eleven cases cover every hypothetical
target at the two stated orders.

## Encodings and certificates

Each base CNF encodes necessary conditions obeyed by every target:

- every vertex has degree exactly six;
- every vertex deletion has a proper 3-colouring witness;
- each witness colour occurs on at least two neighbours of the deleted vertex;
- every induced open neighbourhood is bipartite; and
- the root and root colouring are normalized as above.

The neighbourhood condition is necessary here. A non-bipartite neighbourhood
of size six contains an induced triangle or 5-cycle. Together with its centre
this is a 4-chromatic odd wheel on at most six vertices; deleting a vertex
outside it contradicts vertex-criticality.

These are deliberately weaker than a full characterization. UNSAT of a
necessary-condition formula is enough to exclude a target. No lazy cuts or
solver-generated clauses are part of any base CNF.

Three cases use graph-variable lex-leader clauses under residual vertex
relabelings. The orbit-lexicographically least graph survives every selected
inequality, so these clauses cannot remove a whole orbit. Independent symmetry
verifiers reconstruct the permutations, coordinates, comparator clauses, and
augmented DIMACS files.

| order | partition | proof CNF variables / clauses | symmetry |
|---:|---:|---:|---|
| 16 | `(7,6,2)` | `1800 / 163294` | none |
| 16 | `(7,5,3)` | `1800 / 163294` | none |
| 16 | `(7,4,4)` | `1800 / 163294` | none |
| 16 | `(6,6,3)` | `1800 / 163294` | none |
| 16 | `(6,5,4)` | `1800 / 163294` | none |
| 16 | `(5,5,5)` | `2557 / 167836` | verified factor actions |
| 17 | `(7,7,2)` | `2040 / 283337` | none |
| 17 | `(7,6,3)` | `2040 / 283337` | none |
| 17 | `(7,5,4)` | `2040 / 283337` | none |
| 17 | `(6,6,4)` | `2315 / 284987` | verified generators |
| 17 | `(6,5,5)` | `2321 / 285023` | verified generators |

Every proof CNF has both a DRAT certificate and an LRAT certificate. The
package-level verifier binds each mathematical case to exact SHA-256 hashes,
independently reconstructs the base and symmetry clause families, and can
regenerate every CNF byte for byte.

## Obtain the certificates

The 36 CNF, DRAT, and LRAT files are distributed as the GitHub release asset
`dirac944-certificates-n16-n17.tar.zst`, not as Git objects. The asset has size
259,417,971 bytes and SHA-256
`855ebd2667b9ba4af3b044e58c434fe59779ac0707bd349ebe0378efd82d8284`.

Download the asset into the repository root, then verify and extract it:

```sh
shasum -a 256 -c RELEASE-ASSET.sha256
zstd -d -c dirac944-certificates-n16-n17.tar.zst | tar -xf -
shasum -a 256 -c CERTIFICATES.sha256
```

On Linux, `sha256sum -c` may be substituted for each `shasum` command. The
archive expands to `certificates/`, exactly where all scripts expect it.

## Reproduce the checks

Python 3 and a C compiler are the only required software. First check the
release-file manifest on macOS or Linux, respectively:

```sh
shasum -a 256 -c MANIFEST.sha256
sha256sum -c MANIFEST.sha256
```

The included checker binaries target macOS on ARM64. On another platform, or
to rebuild them from the bundled source, run:

```sh
make -C tools/drat-trim drat-trim lrat-check
```

The exact binaries used for the recorded audit have SHA-256 hashes
`8ee034c3f5754d897f9168875c0b702a9db4f684f55b1cb6033996b0e5e82090`
for `drat-trim` and
`65011ec614a114896762a1b5fd4dcf4942cc51ee8d74007e74f951d85f18c723`
for `lrat-check`; they can be checked with
`shasum -a 256 -c CHECKERS.sha256`.

Check all hashes and encodings, then regenerate every CNF and compare bytes:

```sh
python3 scripts/verify_package.py --regenerate
```

Replay all LRAT and DRAT proofs:

```sh
python3 scripts/verify_package.py --proofs lrat
python3 scripts/verify_package.py --proofs drat
```

The two proof paths can instead be run together with `--proofs all`. Each
successful command ends with `status=VERIFIED`.

Full stdout and stderr from the release audit are preserved in
`verification_logs/regenerate.log`, `verification_logs/lrat.log`, and
`verification_logs/drat.log`. Each log records the exact top-level command,
every child command and its exit status, and the final top-level exit status.

For example, regenerate and independently inspect the order-17 `(6,6,4)`
base and symmetry appendix:

```sh
python3 scripts/generate_base_cnf.py \
  --order 17 --partition 6,6,4 --output /tmp/n17_6-6-4.base.cnf
cmp /tmp/n17_6-6-4.base.cnf certificates/n17_6-6-4.base.cnf

python3 scripts/verify_base_cnf.py \
  --order 17 --partition 6,6,4 \
  --cnf certificates/n17_6-6-4.base.cnf

python3 scripts/add_symmetry_n17.py \
  --order 17 --partition 6,6,4 \
  certificates/n17_6-6-4.base.cnf /tmp/n17_6-6-4.cnf
cmp /tmp/n17_6-6-4.cnf certificates/n17_6-6-4.cnf

python3 scripts/verify_symmetry_n17.py \
  --order 17 --partition 6,6,4 \
  --base certificates/n17_6-6-4.base.cnf \
  --augmented certificates/n17_6-6-4.cnf
```

An individual certificate can be checked directly:

```sh
tools/drat-trim/drat-trim \
  certificates/n17_7-7-2.cnf certificates/n17_7-7-2.drat
tools/drat-trim/lrat-check \
  certificates/n17_7-7-2.cnf certificates/n17_7-7-2.lrat
```

To derive a fresh LRAT certificate from a DRAT certificate and check it:

```sh
tools/drat-trim/drat-trim certificates/n17_7-7-2.cnf \
  certificates/n17_7-7-2.drat -L /tmp/n17_7-7-2.lrat -w
tools/drat-trim/lrat-check certificates/n17_7-7-2.cnf \
  /tmp/n17_7-7-2.lrat
```

## Layout

- `cases.json`: the eleven cases and their exact artifact hashes.
- `CERTIFICATES.sha256`: hashes of all 36 extracted certificate files.
- `CHECKERS.sha256`: hashes of the checker binaries used for the audit.
- `MANIFEST.sha256`: hashes of all files shipped in the Git repository.
- `RELEASE-ASSET.sha256`: hash of the compressed certificate release asset.
- `certificates/`: extracted base/proof CNFs and DRAT/LRAT certificates.
- `scripts/generate_base_cnf.py`: exact base-CNF reconstruction.
- `scripts/verify_base_cnf.py`: independent base-clause verification.
- `scripts/add_symmetry_*.py`: exact symmetry augmentation.
- `scripts/verify_symmetry_*.py`: independent symmetry verification.
- `scripts/verify_package.py`: package-wide hashes, regeneration, and proofs.
- `scripts/build_certificate_asset.py`: deterministic release-asset builder.
- `verification_logs/`: complete output from the recorded release checks.
- `tools/drat-trim/`: bundled checker source, license, and binaries.
