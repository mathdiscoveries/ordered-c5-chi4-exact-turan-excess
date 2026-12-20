# Exact Ordered Turán Number of Interval-Chromatic-4 Ordered 5-Cycles

Pure core Lean 4 (zero Mathlib imports) formalization packaged for the Palomar Registry.
It proves the exact ordered Turán number of the ordered 5-cycles of interval
chromatic number 4.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion destination (prior to release):** https://mathdiscoveries.org/results/ordered-c5-chi4-exact-turan-excess
- **Verification package:** standalone Palomar Lean 4 package (supplied directly prior to release)
- **License:** Apache-2.0

## Files

- `Challenge.lean`: the definitions and the eleven compared statements, each
  with a `sorry` placeholder.
- `Solution.lean`: the eleven statements, proved by the `OrderedC5` library.
- `comparator.json`: the eleven compared theorem names and permitted axioms.
- `OrderedC5/Defs.lean`: the definitions, used by the proofs.
- `OrderedC5/Classify.lean`: which ordered 5-cycles have interval chromatic number 4.
- `OrderedC5/Upper.lean`, `OrderedC5/Extremal.lean`: the upper bounds.
- `OrderedC5/Lower.lean`: the constructions and their edge counts.
- `OrderedC5/Main.lean`: main stated theorems (`patterns_are_five_cycles`, `ordered_turan_number`, `excess_formula`, `turan_reverse`) and supporting reductions.
- `OrderedC5/Lemmas.lean`: the remaining five compared theorems in the form stated in the paper (`path_construction`, `star_construction`, `deletion_triangle_one`, `deletion_triangle_two`, `upper_bound`).
- `OrderedC5/Verify.lean`: prints the kernel axioms used by the 80 explicitly listed public library theorems imported from `OrderedC5`, including all 11 compared theorems (`10` listed first plus `turan_reverse` at query `79`) and `69` supporting library theorems (`OrderedC5/Sanity.lean` and `Solution.lean` are not separately queried).
- `OrderedC5/Sanity.lean`: witnesses for hypotheses and tests of definitions.

## Build and Check

```bash
lake build
lake build OrderedC5.Verify OrderedC5.Sanity
```

`lake build` compiles the default Lake targets (`Challenge`, `Solution`, and the
Lean proof library). The audit modules `OrderedC5.Verify` and `OrderedC5.Sanity`
are built separately, and independent `Challenge`/`Solution` equivalence
checking runs via the external Palomar comparator against `comparator.json`.

## Prior Work

The literature search for this result (in the companion archive at
https://mathdiscoveries.org/results/ordered-c5-chi4-exact-turan-excess)
identified the following related work. These entries credit the literature
screened for this result. The Lean proof uses the core library and proves the
bounds directly.

- J. Pach and G. Tardos, [Forbidden paths and cycles in ordered graphs and matrices](https://doi.org/10.1007/BF02773960), Israel J. Math. 155 (2006), 359–380 ([preprint](https://www.renyi.hu/~pach/publications/matrix052005.pdf))
- A. Methuku and I. Tomon, [Bipartite Turán problems for ordered graphs](https://arxiv.org/abs/1908.03189), Combinatorica 42 (2022), 895–911 ([doi:10.1007/s00493-021-4296-0](https://doi.org/10.1007/s00493-021-4296-0))
- D. Gerbner, H. Hama Karim, and G. Kucheriya, [On Turán-type problems and the abstract chromatic number](https://arxiv.org/abs/2410.09617) (2024)
- C. Reiher, V. Rödl, M. Sales, and M. Schacht, [Relative Turán densities of ordered graphs](https://arxiv.org/abs/2501.06853) (2025)
- [On Relative Ordered Turán Density](https://arxiv.org/abs/2508.05515) (screened by the literature search from its search snippet; not cited in the companion paper)
- D. Bradač et al., [Palettes determine relative Turán densities for ordered graphs](https://arxiv.org/abs/2511.21571) (2025)
- J. Barát, A. Freschi, and G. Tóth, [Matchings avoiding ordered patterns](https://arxiv.org/abs/2512.15461) (2025)
- G. Kucheriya, A. Lo, J. Petr, A. Sgueglia, and J. Yan, [Ordered Ramsey and Turán numbers of alternating paths and their variants](https://arxiv.org/abs/2603.12358) (2026)
- [Extremal theory of ordered graphs](https://doi.org/10.1142/9789813272880_0179) (screened by the literature search from its search snippet; not cited in the companion paper)
- G. Tardos, [Extremal theory of vertex or edge ordered graphs](https://doi.org/10.1017/9781108649094.008), in *Surveys in Combinatorics 2019*, LMS Lecture Note Ser. 456, Cambridge Univ. Press (2019), pp. 221–236 ([Google Books](https://books.google.com/books?id=ffadDwAAQBAJ&pg=PA221))
- D. Korándi, G. Tardos, I. Tomon, and C. Weidert, [On the Turán number of ordered forests](https://doi.org/10.1016/j.jcta.2019.01.006), J. Combin. Theory Ser. A 165 (2019), 32–43 ([arXiv:1711.07723](https://arxiv.org/abs/1711.07723))
- P. Turán, *Eine Extremalaufgabe aus der Graphentheorie*, Mat. Fiz. Lapok 48 (1941), 436–452 (Zbl 0026.26903)
- P. Erdős and A. H. Stone, [On the structure of linear graphs](https://doi.org/10.1090/S0002-9904-1946-08715-7), Bull. Amer. Math. Soc. 52 (1946), 1087–1091
- P. Erdős and M. Simonovits, *A limit theorem in graph theory*, Studia Sci. Math. Hungar. 1 (1966), 51–57 (Zbl 0178.27301)
- M. Simonovits, *A method for solving extremal problems in graph theory, stability problems*, in *Theory of Graphs* (Tihany, 1966), Academic Press (1968), pp. 279–319 (Zbl 0164.24604)
- OEIS Foundation Inc., [Sequence A143975](https://oeis.org/A143975) ($a(n) = \lfloor n(n+3)/3 \rfloor$)
- [Extremal Problems on Graphs with Additional Structure](https://dspace.cuni.cz/handle/20.500.11956/213532) (screened by the literature search from its search snippet; not cited in the companion paper)
- [Extremal and probabilistic problems for discrete structures](https://etheses.bham.ac.uk/id/eprint/15965/) (screened by the literature search from its search snippet; not cited in the companion paper)
- [An Ordered Turán Problem for Bipartite Graphs](https://core.ac.uk/works/248542526) (screened by the literature search from its search snippet; not cited in the companion paper)

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
