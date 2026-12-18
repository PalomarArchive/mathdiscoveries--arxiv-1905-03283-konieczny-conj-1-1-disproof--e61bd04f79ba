# Barriers and Scope (`KoniecznyDisproof`)

## External Lean Barriers

None. All 10 of 10 compared statements in `Challenge.lean` / `Solution.lean` / `comparator.json` (3 main theorems and 7 supporting statements) are proved unconditionally in pure-kernel Lean 4.35 (`0 sorry` outside `Challenge.lean`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only, zero umbrella imports). Note that minimality of length `6` across all shorter sets relies on Konieczny's external Theorem C for `2 <= ell <= 5` (plus the degenerate `ell <= 1` cases) outside the 10 Lean declarations.

## Literature Verification Scope

The formal disproof verifies the negation of Conjecture 1.1 as stated verbatim in J. Konieczny, `arXiv:1905.03283v3` (22 August 2021, read in full text; Konieczny supplies both the conjecture and the foundational carry-recursion framework). Primary and post-2021 works inspected in full text in which no prior refutation of Conjecture 1.1 was identified:
- J. Konieczny, *Algorithmic classification of noncorrelated binary pattern sequences*, `arXiv:1905.03283v3` (22 August 2021, read in full text; published in *J. Number Theory* 223, 2021, 229–254, `doi:10.1016/j.jnt.2020.10.008`, paywalled publisher PDF not accessed).
- Y. Zheng, L. Peng, and T. Kamae, *Spectral properties of pattern sequences of general degrees*, *Nonlinearity* 34(5) (2021), 3411–3428 (`doi:10.1088/1361-6544/abe91a`, `Zbl 1480.11032`, read in full text; Theorem 4(b) and Remark 5 on p. 3414 reprove only Konieczny's sufficiency condition).
- S. Li, *On the Orthogonality of Generalized Pattern Sequences*, `arXiv:2406.16411v1` (GASCom 2024, EPTCS 403, 139–144, `doi:10.4204/EPTCS.403.29`, read in full text).
- L. Mérai and A. Winterhof, *Pseudorandom sequences derived from automatic sequences*, `arXiv:2105.03086v1` (*Cryptogr. Commun.* 14, 2022, 783–815, read in full text).
- R. J. Hendel, *Runs, Squares, Palindromes, and Unbordered Factors of a Family of Binary Pattern Sequences with the All-One Pattern*, `arXiv:2505.20547v5` (2025, read in full text).

Known cited works verified via Crossref, HAL API, and zbMATH metadata/abstracts without full-text retrieval:
- J. Konieczny, *Algorithmic classification of noncorrelated binary pattern sequences*, *Journal of Number Theory* 223 (2021), 229–254 (`doi:10.1016/j.jnt.2020.10.008`, paywalled publisher PDF not accessed; all locators cite the read open-access `arXiv:1905.03283v3` preprint).
- V. Jugé and I. Marcovici, *Finding automatic sequences with few correlations*, *Pure Mathematics and Applications* 30(1) (2022), 75–81 (`doi:10.2478/puma-2022-0012`, `Zbl 1524.68249`, `hal-04323443`) and *RAIRO - Theoretical Informatics and Applications* 58 (2024), 10 (`doi:10.1051/ita/2024008`, `zbmath.org/7833155`, `hal-04522641`): abstract-only comparison (full texts not retrieved due to publisher access/robots limits); reports a classification of binary block-additive sequences through rank `r <= 5` without establishing anticipation, while exact rank-to-length conventions remain unverified from full text.
- Y. Zheng, L. Peng, and T. Kamae, *Characterization of noncorrelated pattern sequences and correlation dimensions*, *Discrete Contin. Dyn. Syst.* 38(10) (2018), 5085–5103 (`doi:10.3934/dcds.2018223`; degree at most 3 classification, metadata verified).
- J.-P. Allouche and P. Liardet, *Generalized Rudin–Shapiro sequences*, *Acta Arithmetica* 60(1) (1991), 1–27 (`doi:10.4064/aa-60-1-1-27`, metadata verified).
- J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*, Cambridge University Press (2003), `doi:10.1017/CBO9780511546563` (metadata verified).

Unidentified citation lead: Google Scholar reports a third citation of Konieczny (2021) beyond Zheng–Peng–Kamae (2021) and Li (2024) that could not be retrieved from public search interfaces.
