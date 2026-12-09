# Ordinary and fractional colouring for the nine-vertex tree T9, two ten-vertex extensions, and broom-bristle trees

Qian Peng (corresponding author) and Peiwei Wu. Version 1.0.0, December 10, 2026.

[Read the preprint](gyarfas-sumner-t9-and-broom-bristle-stars.pdf) or [open the LaTeX source](gyarfas-sumner-t9-and-broom-bristle-stars.tex).

## Results

The tree T9 is obtained by adding a leaf at each of the second, third and fourth vertices of a six-vertex path. Triangle-free graphs with no induced T9 have bounded chromatic number, and their closed two-balls are 16-colourable. Bounding the number of triangles per edge gives an ordinary chromatic bound for each of T9 and two specified ten-vertex trees. A periodic bipartite construction shows exactly how far the ordered-path argument extends the long arm.

For T9, a bound on the chromatic number of closed one-balls implies a bound on that of closed two-balls. The general ordinary problem remains open starting at clique number three with unbounded induced books. At clique cap $k$, the fractional chromatic number is at most $232^{k-1}(k-1)!$. A weighted reduction also bounds the fractional chromatic number for every fixed tree obtained by gluing rooted brooms and bristles of arbitrary lengths at one root.

## Replay the finite proofs

Run the following command from the repository root with Python 3.8 or later. It requires only the standard library.

~~~sh
python3 -B -W error scripts/run_all_verifications.py
~~~

The runner starts each checker in a separate process, then writes [verification_summary.json](verification_summary.json). The summary has fixed ordering and contains neither timestamps nor machine-specific data. An unsuccessful check exits with an error.

| Checker | What it verifies |
| --- | --- |
| [RUP certificate checker](scripts/verify_rup_certificates.py) | Reconstructs each formula from its graph definition, checks every listed induced injection and replays all 67,214 reverse-unit-propagation inferences in five refutations. The compressed proof records are embedded in the script. |
| [Construction checker](scripts/verify_constructions_and_bounds.py) | Reconstructs the sharpness witnesses, both tree censuses, the conflict hosts and alternative packing, and the bounded-book row and marking counts. It checks the fork criterion on 32,768 traces, 3,426 weighted handle instances, and finite cases of the ordered-slice results. |

To inspect the two sets of results separately, run

~~~sh
python3 -B -W error scripts/verify_rup_certificates.py
python3 -B -W error scripts/verify_constructions_and_bounds.py --json
~~~

The five refutations prove the four finite path thresholds and the obstruction on 309 vertices in the fifth Burling graph. The manuscript proves the extensions to all sizes, the local-to-global implications and the fractional bounds. It includes a proof of the rainbow induced-path theorem. It cites the marked-set equipment lemma of Chudnovsky, Scott and Seymour for the length-three fork and the general bristle argument.

## Build and check the release

The LaTeX source includes both TikZ figures, the tables and the bibliography. With Tectonic and its standard TeX bundle, run

~~~sh
SOURCE_DATE_EPOCH=1796860800 tectonic -X compile --keep-logs gyarfas-sumner-t9-and-broom-bristle-stars.tex
~~~

The [source archive](release/gyarfas-sumner-t9-and-broom-bristle-stars-v1.0.0.tar.gz) contains the paper, PDF, scripts, summary, citation metadata and licence. To check the archive and all its source files against the manifest, run the following in the repository root.

~~~sh
shasum -a 256 -c release/SHA256SUMS.txt
~~~

Correspondence goes to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au). Author identifiers are available for [Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669).

The manuscript and verification materials are distributed under [CC BY 4.0](LICENSE).
