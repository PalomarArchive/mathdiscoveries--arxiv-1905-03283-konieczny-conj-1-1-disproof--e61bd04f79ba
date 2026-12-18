/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Palomar Challenge: Counterexample to Konieczny's Conjecture 1.1 (arXiv:1905.03283v3)

Statement-first pure-kernel Lean 4 specification for the length-6 counterexample
`witnessA = 1{0,1}^3 1 ∪ 1{0,1}10{0,1}1` (12 binary words, all beginning and ending with `1`)
refuting Conjecture 1.1 of J. Konieczny (`arXiv:1905.03283v3`, p. 3; *J. Number Theory* 223,
2021, 229-254). Digits are encoded as natural numbers `0`/`1`, and words are `List ℕ` written
most-significant digit first.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace KoniecznyDisproof

/-- Little-endian base-2 digits of `n`, with fuel `fuel ≥ n` sufficient. -/
def bitsLE : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (n % 2) :: bitsLE fuel (n / 2)

/-- `(n)_2`: the base-2 expansion of `n` without leading zeros, most
significant digit first (`(0)_2` is the empty word). -/
def binExpansion (n : ℕ) : List ℕ := (bitsLE n n).reverse

/-- `#(v, w)`: number of pairs `(x, y)` with `w = x v y` (overlaps allowed),
i.e. the number of suffixes of `w` having `v` as a prefix. -/
def factorCount (v w : List ℕ) : ℕ :=
  w.tails.countP (fun t => v.isPrefixOf t)

/-- `#(v, n) = #(v, 0^{|v|-1} (n)_2)`. -/
def patternCount (v : List ℕ) (n : ℕ) : ℕ :=
  factorCount v (List.replicate (v.length - 1) 0 ++ binExpansion n)

/-- The binary pattern sequence `a_A(n) = (-1)^{∑_{v ∈ A} #(v,n)}`. -/
def patternSeq (A : Finset (List ℕ)) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (A.sum fun v => patternCount v n)

/-- `a` is noncorrelated: for every `m ≥ 1` the correlation coefficient
`γ_a(m) = lim_{N→∞} (1/N) ∑_{n<N} a(n) a(n+m)` exists and equals `0`. -/
def Noncorrelated (a : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    Filter.Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        (Finset.range N).sum (fun n => a n * a (n + m)))
      Filter.atTop (nhds 0)

/-- Theorem C hypothesis: `A` is a finite set of patterns over `{0,1}`, all of which
begin and end with `1`. -/
def BeginsEndsWithOne (A : Finset (List ℕ)) : Prop :=
  ∀ v ∈ A, (∀ d ∈ v, d < 2) ∧ v.head? = some 1 ∧ v.getLast? = some 1

/-- `ℓ`: the length of the longest word in `A`. -/
def maxLen (A : Finset (List ℕ)) : ℕ :=
  A.sup List.length

/-- `1{0,1}^{ℓ-2}1 ⊆ A`. -/
def ContainsAllOneStarOne (A : Finset (List ℕ)) (ℓ : ℕ) : Prop :=
  ∀ u : List ℕ, u.length = ℓ - 2 → (∀ d ∈ u, d < 2) →
    (1 :: u ++ [1]) ∈ A

/-- Explicit 12-word counterexample pattern set `1{0,1}^3 1 ∪ 1{0,1}10{0,1}1` of maximum length 6. -/
def witnessA : Finset (List ℕ) :=
  { [1, 0, 0, 0, 1], [1, 0, 0, 1, 1], [1, 0, 1, 0, 1], [1, 0, 1, 1, 1],
    [1, 1, 0, 0, 1], [1, 1, 0, 1, 1], [1, 1, 1, 0, 1], [1, 1, 1, 1, 1],
    [1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 1, 1], [1, 1, 1, 0, 0, 1], [1, 1, 1, 0, 1, 1] }

/-- Mod-2 bit function governing the odd step multiplier of `patternSeq witnessA`. -/
def epsBitVal (r : ℕ) : ℕ :=
  let x := r % 32
  ((x / 8) % 2 + ((x / 16) % 2) * ((x / 4) % 2) * (1 - (x / 2) % 2)) % 2

/-- Integer sign `±1` associated with `epsBitVal r`. -/
def epsInt (r : ℕ) : ℤ :=
  if epsBitVal r = 1 then -1 else 1

/-- Real sign `±1` appearing in `patternSeq witnessA (2 * n + 1) = eps n * patternSeq witnessA n`. -/
def eps (r : ℕ) : ℝ := (epsInt r : ℝ)

/-- Exact integer limit `v(m, r) ∈ {-1, 0, 1}` for residue class `r (mod 32)` at shift `m`. -/
def limValInt (m r : ℕ) : ℤ :=
  match m with
  | 0 => 1
  | 1 =>
    if r % 2 = 0 then (epsInt (r / 2) + epsInt (r / 2 + 16)) / 2
    else if r = 9 then 1
    else if r = 25 then -1
    else 0
  | 3 =>
    if r = 8 then 1
    else if r = 24 then -1
    else 0
  | _ => 0

/-- Real-valued residue-class correlation limit `limVal m r`. -/
def limVal (m r : ℕ) : ℝ := (limValInt m r : ℝ)

/-- Partial correlation sum along the arithmetic progression `32 * k + r` (`k < N`). -/
def resSum (a : ℕ → ℝ) (m r N : ℕ) : ℝ :=
  (Finset.range N).sum (fun k => a (32 * k + r) * a (32 * k + r + m))

/-- C1: The counterexample set `witnessA` has cardinality 12. -/
theorem witnessA_card : witnessA.card = 12 := by sorry

/-- C2: Every word in `witnessA` is a binary word over `{0, 1}` beginning and ending with `1`. -/
theorem witnessA_beginsEndsWithOne : BeginsEndsWithOne witnessA := by sorry

/-- C3: The longest word in `witnessA` has length 6. -/
theorem witnessA_maxLen : maxLen witnessA = 6 := by sorry

/-- C4: `witnessA` does not contain all words of the form `1{0,1}^4 1`. -/
theorem witnessA_not_containsAll : ¬ ContainsAllOneStarOne witnessA 6 := by sorry

/-- C5: Even-step dilation invariance `a(2n) = a(n)` for `a = patternSeq witnessA`. -/
theorem patternSeq_witnessA_even (n : ℕ) :
    patternSeq witnessA (2 * n) = patternSeq witnessA n := by sorry

/-- C6: Odd-step 32-periodic multiplier recurrence `a(2n + 1) = eps n * a(n)`. -/
theorem patternSeq_witnessA_odd (n : ℕ) :
    patternSeq witnessA (2 * n + 1) = eps n * patternSeq witnessA n := by sorry

/-- C7: Exact residue-class correlation limits along every progression `32k + r` (`r < 32`). -/
theorem witnessA_resSum_tendsto (m r : ℕ) (hr : r < 32) :
    Filter.Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) * resSum (patternSeq witnessA) m r N)
      Filter.atTop (nhds (limVal m r)) := by sorry

/-- C8: For every shift `m ≥ 1`, the 32 residue-class limits sum to `0`. -/
theorem limVal_sum_zero (m : ℕ) (hm : 1 ≤ m) :
    (Finset.range 32).sum (fun r => limVal m r) = 0 := by sorry

/-- C9: The binary pattern sequence `patternSeq witnessA` is noncorrelated. -/
theorem witnessA_noncorrelated : Noncorrelated (patternSeq witnessA) := by sorry

/-- C10: Disproof of Konieczny's Conjecture 1.1 (`arXiv:1905.03283v3`). -/
theorem not_conjecture_1_1 :
    ¬ (∀ (A : Finset (List ℕ)), BeginsEndsWithOne A →
        Noncorrelated (patternSeq A) →
        2 ≤ maxLen A ∧ ContainsAllOneStarOne A (maxLen A)) := by sorry

end KoniecznyDisproof
