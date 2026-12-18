# Counterexample to Konieczny's Conjecture 1.1 (`KoniecznyDisproof`)

Standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`, zero umbrella imports, zero `sorry` outside `Challenge.lean`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) formalization refuting Conjecture 1.1 of J. Konieczny (*Algorithmic classification of noncorrelated binary pattern sequences*, `arXiv:1905.03283v3`, p. 3; *J. Number Theory* 223 (2021), 229-254).

## Result Summary

For a finite set `A` of binary words beginning and ending with `1`, let `a_A(n) = (-1)^{∑_{v ∈ A} #(v, n)}`, where `#(v, n)` counts overlapping occurrences of `v` in `0^{|v|-1} (n)_2`. Conjecture 1.1 of Konieczny (`arXiv:1905.03283v3`) proposed that whenever `a_A` is noncorrelated (`lim_{N → ∞} (1 / N) ∑_{n < N} a_A(n) a_A(n + m) = 0` for all `m ≥ 1`), `A` must contain all words in `1{0,1}^{ℓ-2} 1` where `ℓ = max_{v ∈ A} |v|`.

We exhibit the explicit 12-word counterexample pattern set of maximum length `6`:
`witnessA = 1{0,1}^3 1 ∪ 1{0,1}10{0,1}1` (8 length-5 words and 4 of the 16 length-6 words in `1{0,1}^4 1`, omitting `100001`).

All 10 compared declarations in `Challenge.lean` / `Solution.lean` / `comparator.json` (3 main theorems and 7 supporting statements) are proved unconditionally in `KoniecznyDisproof/Basic.lean`:
1. `witnessA_card`: `witnessA.card = 12`
2. `witnessA_beginsEndsWithOne`: every word in `witnessA` is over `{0, 1}` and begins and ends with `1`
3. `witnessA_maxLen`: `maxLen witnessA = 6`
4. `witnessA_not_containsAll`: `¬ ContainsAllOneStarOne witnessA 6`
5. `patternSeq_witnessA_even`: `patternSeq witnessA (2 * n) = patternSeq witnessA n`
6. `patternSeq_witnessA_odd`: `patternSeq witnessA (2 * n + 1) = eps n * patternSeq witnessA n`
7. `witnessA_resSum_tendsto`: exact residue-class correlation limits `limVal m r ∈ {-1, 0, 1}` along `32k + r` (`r < 32`)
8. `limVal_sum_zero`: `∑_{r < 32} limVal m r = 0` for every `m ≥ 1`
9. `witnessA_noncorrelated`: `Noncorrelated (patternSeq witnessA)`
10. `not_conjecture_1_1`: negation of Konieczny's Conjecture 1.1

## Package Layout

- `Challenge.lean`: standalone statement-first specification declaring all 16 definitions and 10 compared theorem statements (intentional Palomar Comparator `sorry` placeholders).
- `KoniecznyDisproof/Defs.lean`: core definitions matching `Challenge.lean` verbatim.
- `KoniecznyDisproof/Basic.lean`: complete pure-kernel proofs of all 10 compared theorems.
- `KoniecznyDisproof/Sanity.lean`: standalone affirmative and negative tests covering all 16 definitions plus 4 required hypothesis-satisfiability witnesses and 2 additional universal-binder witnesses.
- `KoniecznyDisproof/Verify.lean`: `#print axioms` audit over all 10 public proved theorems in `KoniecznyDisproof`.
- `Solution.lean` and `comparator.json`: Palomar Comparator entrypoint and comparison manifest.

## Build and Verification Commands

Run from this directory (`lean/`):

```bash
lake build KoniecznyDisproof KoniecznyDisproof.Verify KoniecznyDisproof.Sanity
```

## Prior Work and References

Five primary and post-2021 works inspected in full text:
- J. Konieczny, *Algorithmic classification of noncorrelated binary pattern sequences*, `arXiv:1905.03283v3` (22 August 2021, read in full text; defines `#(v, n)`, `a_A(n)`, noncorrelated sequences, Theorem C for `ℓ ≤ 5`, and Conjecture 1.1 on p. 3 refuted here).
- Y. Zheng, L. Peng, and T. Kamae, *Spectral properties of pattern sequences of general degrees*, *Nonlinearity* 34(5) (2021), 3411-3428 (`doi:10.1088/1361-6544/abe91a`, `Zbl 1480.11032`, read in full text; Theorem 4(b) and Remark 5 on p. 3414 reprove only Konieczny's sufficiency condition).
- S. Li, *On the Orthogonality of Generalized Pattern Sequences*, `arXiv:2406.16411v1` (GASCom 2024, EPTCS 403, 139-144, `doi:10.4204/EPTCS.403.29`, read in full text).
- L. Mérai and A. Winterhof, *Pseudorandom sequences derived from automatic sequences*, `arXiv:2105.03086v1` (Cryptogr. Commun. 14, 2022, 783-815, read in full text).
- R. J. Hendel, *Runs, Squares, Palindromes, and Unbordered Factors of a Family of Binary Pattern Sequences with the All-One Pattern*, `arXiv:2505.20547v5` (2025, read in full text).

Six cited works verified via Crossref, HAL API, and zbMATH metadata/abstracts without full-text retrieval:
- J. Konieczny, *Algorithmic classification of noncorrelated binary pattern sequences*, *J. Number Theory* 223 (2021), 229-254 (`doi:10.1016/j.jnt.2020.10.008`, paywalled publisher PDF not accessed; all locators cite `arXiv:1905.03283v3`).
- V. Jugé and I. Marcovici, *Finding automatic sequences with few correlations*, *Pure Mathematics and Applications* 30(1) (2022), 75-81 (`doi:10.2478/puma-2022-0012`, `Zbl 1524.68249`, `hal-04323443`) and *RAIRO - Theoretical Informatics and Applications* 58 (2024), 10 (`doi:10.1051/ita/2024008`, `zbmath.org/7833155`, `hal-04522641`): abstract-only comparison (full texts not retrieved due to publisher access/robots limits); reports a classification of binary block-additive sequences through rank `r <= 5` without establishing anticipation, while exact rank-to-length conventions remain unverified from full text.
- Y. Zheng, L. Peng, and T. Kamae, *Characterization of noncorrelated pattern sequences and correlation dimensions*, *Discrete Contin. Dyn. Syst.* 38(10) (2018), 5085-5103 (`doi:10.3934/dcds.2018223`; metadata-verified degree <= 3 background).
- J.-P. Allouche and P. Liardet, *Generalized Rudin-Shapiro sequences*, *Acta Arithmetica* 60(1) (1991), 1-27 (`doi:10.4064/aa-60-1-1-27`; metadata-verified classical Rudin-Shapiro background).
- J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*, Cambridge University Press, 2003 (`doi:10.1017/CBO9780511546563`; metadata-verified standard monograph).

Unidentified citation lead: Google Scholar reports a third citation of Konieczny (2021) beyond Zheng–Peng–Kamae (2021) and Li (2024) that could not be retrieved from public search interfaces.

## Disclosure

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
