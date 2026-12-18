/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KoniecznyDisproof.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Pure-Kernel Disproof of Konieczny's Conjecture 1.1 (arXiv:1905.03283v3)

Proves all 10 compared theorems in `Challenge.lean` for the 12-word length-6 counterexample
pattern set `witnessA = 1{0,1}^3 1 ∪ 1{0,1}10{0,1}1`:
* `witnessA_card`, `witnessA_beginsEndsWithOne`, `witnessA_maxLen`, `witnessA_not_containsAll`;
* `patternSeq_witnessA_even` (`a(2n) = a(n)`) and `patternSeq_witnessA_odd` (`a(2n+1) = eps n * a(n)`);
* `witnessA_resSum_tendsto` (exact integer residue-class correlation limits `limVal m r ∈ {-1, 0, 1}`);
* `limVal_sum_zero` (`∑_{r < 32} limVal m r = 0` for all `m ≥ 1`);
* `witnessA_noncorrelated` (`Noncorrelated (patternSeq witnessA)`);
* `not_conjecture_1_1` (refutation of Conjecture 1.1 of Konieczny, `arXiv:1905.03283v3`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace KoniecznyDisproof

open Filter Finset

section Internal

private def epsParityInt (b r : ℕ) : ℤ :=
  if b % 2 = 0 then 1 else epsInt r

private def epsParity (b r : ℕ) : ℝ := (epsParityInt b r : ℝ)

private lemma epsBitVal_mod32 (r : ℕ) : epsBitVal (r % 32) = epsBitVal r := by
  simp [epsBitVal]

private lemma epsInt_mod32 (r : ℕ) : epsInt (r % 32) = epsInt r := by
  simp [epsInt, epsBitVal_mod32]

private lemma eps_mod32 (r : ℕ) : eps (r % 32) = eps r := by
  simp [eps, epsInt_mod32]

private lemma epsInt_add_mul32 (k r : ℕ) : epsInt (32 * k + r) = epsInt r := by
  simp [epsInt, epsBitVal, Nat.add_mod]

private lemma epsParity_add_mul32 (b k r : ℕ) :
    epsParity b (32 * k + r) = epsParity b r := by
  simp [epsParity, epsParityInt, epsInt_add_mul32]

private lemma epsParity_abs_eq_one (b r : ℕ) : |epsParity b r| = 1 := by
  unfold epsParity epsParityInt epsInt
  split_ifs <;> norm_num

private lemma epsParity_mul_self (b r : ℕ) : epsParity b r * epsParity b r = 1 := by
  unfold epsParity epsParityInt epsInt
  split_ifs <;> norm_num

/-! ### Part 1: Combinatorial properties of `witnessA` -/

private lemma witnessA_beginsEndsWithOne_impl : BeginsEndsWithOne witnessA := by
  intro v hv
  simp only [witnessA, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by intro d hd; simp at hd; omega, rfl, rfl⟩

private lemma witnessA_maxLen_impl : maxLen witnessA = 6 := by
  decide

private lemma witnessA_not_containsAll_impl : ¬ ContainsAllOneStarOne witnessA 6 := by
  intro h
  have hmem : (1 :: [0, 0, 0, 0] ++ [1]) ∈ witnessA :=
    h [0, 0, 0, 0] rfl (by intro d hd; simp at hd; omega)
  revert hmem
  decide

/-! ### Part 2: Binary recurrence `a(2n) = a(n)` and `a(2n+1) = eps(n % 32) * a(n)` -/

private lemma bitsLE_agree (n : ℕ) : ∀ k, n ≤ k → bitsLE k n = bitsLE n n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hk
    cases n with
    | zero => cases k <;> simp [bitsLE]
    | succ n =>
      cases k with
      | zero => omega
      | succ k =>
        simp only [bitsLE, Nat.succ_ne_zero, ↓reduceIte]
        rw [ih ((n + 1) / 2) (by omega) k (by omega),
            ih ((n + 1) / 2) (by omega) n (by omega)]

private lemma binExpansion_two_mul_add (n b : ℕ) (hb : b < 2) (hpos : 2 * n + b ≠ 0) :
    binExpansion (2 * n + b) = binExpansion n ++ [b] := by
  have d : bitsLE (2 * n + b) (2 * n + b) = b :: bitsLE n n := by
    conv_lhs => arg 1; rw [show 2 * n + b = (2 * n + b - 1) + 1 by omega]
    simp only [bitsLE, hpos, ↓reduceIte]
    rw [show (2 * n + b) % 2 = b by omega,
        show (2 * n + b) / 2 = n by omega, bitsLE_agree n _ (by omega)]
  simp [binExpansion, d]

private lemma isPrefixOf_append_singleton {v w : List ℕ} {b : ℕ} (hv : v ≠ []) :
    v.isPrefixOf (w ++ [b]) = (v.isPrefixOf w || decide (v = w ++ [b])) := by
  induction v generalizing w with
  | nil => exact (hv rfl).elim
  | cons x xs ih =>
    cases w with
    | nil =>
      cases xs with
      | nil => by_cases hxb : x = b <;> simp [List.isPrefixOf, hxb]
      | cons y ys => simp [List.isPrefixOf]
    | cons y ys =>
      cases xs with
      | nil =>
        by_cases hxy : x = y
        · subst hxy; simp [List.isPrefixOf]
        · have hbeq : (x == y) = false := beq_eq_false_iff_ne.mpr hxy
          simp [List.isPrefixOf, hxy, hbeq]
      | cons z zs =>
        by_cases hxy : x = y
        · subst hxy
          simpa [List.isPrefixOf] using ih (w := ys) (List.cons_ne_nil z zs)
        · have hbeq : (x == y) = false := beq_eq_false_iff_ne.mpr hxy
          simp [List.isPrefixOf, hxy, hbeq]

private lemma factorCount_append_singleton (v w : List ℕ) (b : ℕ) (hv : v ≠ []) :
    factorCount v (w ++ [b]) =
      factorCount v w + if v.isSuffixOf (w ++ [b]) then 1 else 0 := by
  induction w with
  | nil =>
    unfold factorCount
    have hpre : v.isPrefixOf [b] = decide (v = [b]) := by
      have hnil : v.isPrefixOf [] = false := by
        cases v with | nil => exact (hv rfl).elim | cons _ _ => rfl
      have := isPrefixOf_append_singleton (w := []) (b := b) hv
      simpa [hnil] using this
    have hsuf : v.isSuffixOf [b] = decide (v = [b]) := by
      cases v with
      | nil => exact (hv rfl).elim
      | cons x xs =>
        cases xs with
        | nil => by_cases hxb : x = b <;> simp [List.isSuffixOf, List.isPrefixOf, hxb]
        | cons y ys =>
          have hfalse : (x :: y :: ys).isSuffixOf [b] = false := by
            cases h : (x :: y :: ys).isSuffixOf [b] with
            | false => rfl
            | true =>
              have hlen := List.IsSuffix.length_le (List.isSuffixOf_iff_suffix.mp h)
              simp at hlen
          simp [hfalse]
    simp only [List.nil_append, List.tails, List.countP_cons, List.countP_nil, hpre, hsuf]
  | cons d w ih =>
    unfold factorCount at *
    simp only [List.cons_append, List.tails_cons, List.countP_cons]
    rw [ih]
    have hp : v.isPrefixOf (d :: (w ++ [b])) =
        (v.isPrefixOf (d :: w) || decide (v = d :: (w ++ [b]))) := by
      simpa [List.cons_append] using isPrefixOf_append_singleton (w := d :: w) (b := b) hv
    have hsuf : v.isSuffixOf (d :: (w ++ [b])) =
        (decide (v = d :: (w ++ [b])) || v.isSuffixOf (w ++ [b])) := by
      simp only [List.isSuffixOf, List.reverse_cons]
      have hrv : v.reverse ≠ [] := by simp [hv]
      rw [isPrefixOf_append_singleton hrv]
      have heq : (v.reverse = (w ++ [b]).reverse ++ [d]) ↔ (v = d :: (w ++ [b])) := by
        constructor
        · intro h
          have := congrArg List.reverse h
          simpa using this
        · intro h; subst h; simp
      by_cases h : v = d :: (w ++ [b])
      · simp [h]
      · simp [h]
    simp only [hp, hsuf]
    by_cases h1 : v = d :: (w ++ [b])
    · have hnp : v.isPrefixOf (d :: w) = false := by
        rw [h1]
        have hlen : (d :: (w ++ [b])).length > (d :: w).length := by simp
        cases hpre : (d :: (w ++ [b])).isPrefixOf (d :: w) with
        | false => rfl
        | true =>
          have := List.IsPrefix.length_le (List.isPrefixOf_iff_prefix.mp hpre)
          omega
      have hns : v.isSuffixOf (w ++ [b]) = false := by
        rw [h1]
        have hlen : (d :: (w ++ [b])).length > (w ++ [b]).length := by simp
        cases hs : (d :: (w ++ [b])).isSuffixOf (w ++ [b]) with
        | false => rfl
        | true =>
          have := List.IsSuffix.length_le (List.isSuffixOf_iff_suffix.mp hs)
          omega
      simp only [hnp, hns, Bool.false_eq_true, ↓reduceIte]
      simp only [h1, decide_true, Bool.or_true, Bool.true_or, ↓reduceIte]
    · simp [h1]
      omega

private lemma isSuffixOf_append_one_zero (u w : List ℕ) :
    (u ++ [1]).isSuffixOf (w ++ [0]) = false := by
  simp [List.isSuffixOf, List.isPrefixOf]

private lemma isSuffixOf_append_one_one (u w : List ℕ) :
    (u ++ [1]).isSuffixOf (w ++ [1]) = u.isSuffixOf w := by
  simp [List.isSuffixOf]

/-- Fixed-width `k`-bit big-endian expansion of `n % 2^k`. -/
private def padBits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => padBits k (n / 2) ++ [n % 2]

private lemma padBits_length (k n : ℕ) : (padBits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [padBits, ih]

private lemma padBits_mod (k n : ℕ) : padBits k (n % 2 ^ k) = padBits k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [padBits]
    have h1 : n % 2 ^ (k + 1) / 2 = (n / 2) % 2 ^ k := by
      rw [pow_succ, Nat.mod_mul_left_div_self]
    have h2 : n % 2 ^ (k + 1) % 2 = n % 2 := by
      rw [pow_succ]
      exact Nat.mod_mul_left_mod n (2 ^ k) 2
    rw [h1, h2, ih]

private lemma padBits_isSuffix (k n : ℕ) :
    padBits k n <:+ List.replicate k 0 ++ binExpansion n := by
  induction k generalizing n with
  | zero => exact List.nil_suffix
  | succ k ih =>
    by_cases hn : n = 0
    · subst hn
      have h0 : ∀ m, padBits m 0 = List.replicate m 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp [padBits, ihm, List.replicate_succ']
      rw [h0 (k + 1)]
      simp [binExpansion, bitsLE]
    · have hbin : binExpansion n = binExpansion (n / 2) ++ [n % 2] := by
        have h := binExpansion_two_mul_add (n / 2) (n % 2) (Nat.mod_lt n (by decide)) (by omega)
        simpa [Nat.div_add_mod] using h
      rw [padBits, hbin, ← List.append_assoc]
      have hstep : padBits k (n / 2) <:+ List.replicate (k + 1) 0 ++ binExpansion (n / 2) := by
        rw [List.replicate_succ, List.cons_append]
        exact (ih (n / 2)).trans (List.suffix_cons 0 _)
      rcases hstep with ⟨t, ht⟩
      exact ⟨t, by rw [← List.append_assoc, ht]⟩

private lemma suffix_padBits5_iff (u : List ℕ) (hu : u.length ≤ 5) (n : ℕ) :
    u.isSuffixOf (List.replicate u.length 0 ++ binExpansion n) =
      u.isSuffixOf (padBits 5 (n % 32)) := by
  rw [show (32 : ℕ) = 2 ^ 5 by norm_num, padBits_mod 5 n]
  have h5 := padBits_isSuffix 5 n
  have hsub : List.replicate u.length 0 ++ binExpansion n <:+
      List.replicate 5 0 ++ binExpansion n := by
    have hrep : List.replicate 5 0 = List.replicate (5 - u.length) 0 ++ List.replicate u.length 0 := by
      rw [← List.replicate_add]; congr 1; omega
    rw [hrep, List.append_assoc]
    exact List.suffix_append _ _
  have hlen1 : u.length ≤ (List.replicate u.length 0 ++ binExpansion n).length := by simp
  have hlen2 : u.length ≤ (padBits 5 n).length := by rw [padBits_length]; exact hu
  -- Both lists are suffixes of `W = List.replicate 5 0 ++ binExpansion n` of length ≥ u.length,
  -- hence `u` is a suffix of one iff it is a suffix of `W` iff it is a suffix of the other.
  have aux : ∀ {A B : List ℕ}, A <:+ B → u.length ≤ A.length → (u <:+ A ↔ u <:+ B) := by
    intro A B hAB hlu
    constructor
    · exact fun huA => huA.trans hAB
    · intro huB
      rcases hAB with ⟨t1, ht1⟩
      rcases huB with ⟨t2, ht2⟩
      have hrev : A.reverse <+: B.reverse := by
        use t1.reverse; rw [← ht1, List.reverse_append]
      have hurev : u.reverse <+: B.reverse := by
        use t2.reverse; rw [← ht2, List.reverse_append]
      have htake1 : B.reverse.take u.length = u.reverse := by
        rcases hurev with ⟨s, hs⟩
        rw [← hs, List.take_left' (by simp)]
      have htake2 : B.reverse.take A.length = A.reverse := by
        rcases hrev with ⟨s, hs⟩
        rw [← hs, List.take_left' (by simp)]
      have hpref : u.reverse <+: A.reverse := by
        rw [← htake1, ← htake2]
        have : (B.reverse.take A.length).take u.length = B.reverse.take u.length := by
          rw [List.take_take, Nat.min_eq_left hlu]
        rw [← this]
        exact List.take_prefix _ _
      rcases hpref with ⟨s, hs⟩
      refine ⟨s.reverse, ?_⟩
      have := congrArg List.reverse hs
      simpa using this
  have hiff : u <:+ (List.replicate u.length 0 ++ binExpansion n) ↔ u <:+ padBits 5 n :=
    (aux hsub hlen1).trans (aux h5 hlen2).symm
  cases hL : u.isSuffixOf (List.replicate u.length 0 ++ binExpansion n) <;>
    cases hR : u.isSuffixOf (padBits 5 n)
  · rfl
  · exfalso
    have h1 := List.isSuffixOf_iff_suffix.mp hR
    have h2 := List.isSuffixOf_iff_suffix.mpr (hiff.mpr h1)
    rw [hL] at h2
    exact Bool.false_ne_true h2
  · exfalso
    have h1 := List.isSuffixOf_iff_suffix.mp hL
    have h2 := List.isSuffixOf_iff_suffix.mpr (hiff.mp h1)
    rw [hR] at h2
    exact Bool.false_ne_true h2
  · rfl

private lemma patternCount_even_of_endsOne (u : List ℕ) (n : ℕ) :
    patternCount (u ++ [1]) (2 * n) = patternCount (u ++ [1]) n := by
  by_cases hn : n = 0
  · subst hn; rfl
  · unfold patternCount
    have hlen : (u ++ [1]).length - 1 = u.length := by simp
    have hbin : binExpansion (2 * n) = binExpansion n ++ [0] := by
      simpa using binExpansion_two_mul_add n 0 (by decide) (by omega)
    rw [hlen, hbin, ← List.append_assoc,
        factorCount_append_singleton (u ++ [1]) _ 0 (by simp),
        isSuffixOf_append_one_zero]
    simp

private lemma patternCount_odd_of_endsOne (u : List ℕ) (hu : u.length ≤ 5) (n : ℕ) :
    patternCount (u ++ [1]) (2 * n + 1) =
      patternCount (u ++ [1]) n + if u.isSuffixOf (padBits 5 (n % 32)) then 1 else 0 := by
  unfold patternCount
  have hlen : (u ++ [1]).length - 1 = u.length := by simp
  rw [hlen, binExpansion_two_mul_add n 1 (by decide) (by omega), ← List.append_assoc,
      factorCount_append_singleton (u ++ [1]) _ 1 (by simp),
      isSuffixOf_append_one_one, suffix_padBits5_iff u hu n]

private lemma witnessA_odd_sum_parity :
    ∀ x : Fin 32,
      (witnessA.sum (fun v => if v.dropLast.isSuffixOf (padBits 5 x.val) then 1 else 0)) % 2 =
        epsBitVal x.val := by
  decide

private lemma patternSeq_witnessA_even_impl (n : ℕ) :
    patternSeq witnessA (2 * n) = patternSeq witnessA n := by
  unfold patternSeq
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  have hbe := witnessA_beginsEndsWithOne_impl v hv
  have hne : v ≠ [] := by intro h; subst h; simp at hbe
  have hlast : v.getLast hne = 1 := by
    have := hbe.2.2
    rw [List.getLast?_eq_some_getLast hne] at this
    exact Option.some.inj this
  have hv_eq : v = v.dropLast ++ [1] := by
    conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
  rw [hv_eq, patternCount_even_of_endsOne]

private lemma patternSeq_witnessA_odd_impl (n : ℕ) :
    patternSeq witnessA (2 * n + 1) = eps n * patternSeq witnessA n := by
  unfold patternSeq
  have hsum : (∑ v ∈ witnessA, patternCount v (2 * n + 1)) =
      (∑ v ∈ witnessA, patternCount v n) +
      (∑ v ∈ witnessA, if v.dropLast.isSuffixOf (padBits 5 (n % 32)) then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hbe := witnessA_beginsEndsWithOne_impl v hv
    have hne : v ≠ [] := by intro h; subst h; simp at hbe
    have hlast : v.getLast hne = 1 := by
      have := hbe.2.2
      rw [List.getLast?_eq_some_getLast hne] at this
      exact Option.some.inj this
    have hv_eq : v = v.dropLast ++ [1] := by
      conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
    have hlen : v.dropLast.length ≤ 5 := by
      have hle : v.length ≤ maxLen witnessA := Finset.le_sup (f := List.length) hv
      rw [witnessA_maxLen_impl] at hle
      simp; omega
    conv_lhs => rw [hv_eq]
    rw [patternCount_odd_of_endsOne _ hlen n, ← hv_eq]
  rw [hsum, pow_add, mul_comm]
  apply congrArg (· * (-1 : ℝ) ^ (∑ v ∈ witnessA, patternCount v n))
  have hpar := witnessA_odd_sum_parity ⟨n % 32, Nat.mod_lt n (by decide)⟩
  rw [epsBitVal_mod32] at hpar
  set S := ∑ v ∈ witnessA, if v.dropLast.isSuffixOf (padBits 5 (n % 32)) then 1 else 0
  have hpow : (-1 : ℝ) ^ S = (-1 : ℝ) ^ (S % 2) := by
    conv_lhs => rw [← Nat.div_add_mod S 2, pow_add, pow_mul]
    norm_num
  rw [hpow, hpar]
  unfold eps epsInt
  have hlt : epsBitVal n < 2 := Nat.mod_lt _ (by decide)
  interval_cases (epsBitVal n) <;> norm_num

private lemma patternSeq_witnessA_mul_self (n : ℕ) :
    patternSeq witnessA n * patternSeq witnessA n = 1 := by
  unfold patternSeq
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma patternSeq_witnessA_abs (n : ℕ) : |patternSeq witnessA n| = 1 := by
  unfold patternSeq
  simp

/-! ### Part 3: Exact residue-class correlation limits and `Noncorrelated` proof -/


private lemma limValInt_abs_le_one (m r : ℕ) : |limVal m r| ≤ 1 := by
  unfold limVal limValInt
  cases m with
  | zero => norm_num
  | succ m =>
    cases m with
    | zero =>
      have hle : |(if r % 2 = 0 then (epsInt (r / 2) + epsInt (r / 2 + 16)) / 2
          else if r = 9 then 1 else if r = 25 then -1 else 0 : ℤ)| ≤ 1 := by
        split_ifs
        · unfold epsInt; split_ifs <;> decide
        · decide
        · decide
        · decide
      exact_mod_cast hle
    | succ m =>
      cases m with
      | zero => norm_num
      | succ m =>
        cases m with
        | zero => split_ifs <;> norm_num
        | succ m => simp

private lemma limValInt_sum_zero (m : ℕ) (hm : 1 ≤ m) :
    (∑ r ∈ Finset.range 32, limVal m r) = 0 := by
  have hint : (∑ r ∈ Finset.range 32, limValInt m r) = 0 := by
    match m with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | m + 4 => simp [limValInt]
  have : (∑ r ∈ Finset.range 32, limVal m r) = ((∑ r ∈ Finset.range 32, limValInt m r : ℤ) : ℝ) := by
    simp [limVal]
  rw [this, hint]
  simp

private lemma limValInt_rec_small :
    ∀ m : Fin 8, ∀ r : Fin 32,
      2 * limValInt m.val r.val =
        epsParityInt (r.val % 2) (r.val / 2) *
          epsParityInt ((r.val + m.val) % 2) (r.val / 2 + ((r.val + m.val) / 2 - r.val / 2)) *
          limValInt ((r.val + m.val) / 2 - r.val / 2) (r.val / 2) +
        epsParityInt (r.val % 2) (r.val / 2 + 16) *
          epsParityInt ((r.val + m.val) % 2) (r.val / 2 + 16 + ((r.val + m.val) / 2 - r.val / 2)) *
          limValInt ((r.val + m.val) / 2 - r.val / 2) (r.val / 2 + 16) := by
  decide

private lemma limVal_rec (m r : ℕ) (hr : r < 32) :
    2 * limVal m r =
      epsParity (r % 2) (r / 2) *
        epsParity ((r + m) % 2) (r / 2 + ((r + m) / 2 - r / 2)) *
        limVal ((r + m) / 2 - r / 2) (r / 2) +
      epsParity (r % 2) (r / 2 + 16) *
        epsParity ((r + m) % 2) (r / 2 + 16 + ((r + m) / 2 - r / 2)) *
        limVal ((r + m) / 2 - r / 2) (r / 2 + 16) := by
  by_cases hm : m < 8
  · have h := limValInt_rec_small ⟨m, hm⟩ ⟨r, hr⟩
    unfold limVal epsParity
    exact_mod_cast h
  · have hd : 4 ≤ (r + m) / 2 - r / 2 := by omega
    have hlm : limVal m r = 0 := by
      unfold limVal limValInt
      match m with
      | 0 | 1 | 2 | 3 => omega
      | m + 4 => simp
    have hld : ∀ x, limVal ((r + m) / 2 - r / 2) x = 0 := by
      intro x
      unfold limVal limValInt
      generalize hdd : (r + m) / 2 - r / 2 = d at hd ⊢
      match d with
      | 0 | 1 | 2 | 3 => omega
      | d + 4 => simp
    rw [hlm, hld, hld]
    ring


private lemma pair_sum_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (2 * N), f i =
      ∑ i ∈ Finset.range N, (f (2 * i) + f (2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma patternSeq_step (n b : ℕ) (hb : b < 2) :
    patternSeq witnessA (2 * n + b) = epsParity b n * patternSeq witnessA n := by
  interval_cases b
  · simp [epsParity, epsParityInt, patternSeq_witnessA_even_impl]
  · simp [epsParity, epsParityInt, eps, patternSeq_witnessA_odd_impl]

private lemma resSum_two_mul (m r N : ℕ) :
    resSum (patternSeq witnessA) m r (2 * N) =
      epsParity (r % 2) (r / 2) *
        epsParity ((r + m) % 2) (r / 2 + ((r + m) / 2 - r / 2)) *
        resSum (patternSeq witnessA) ((r + m) / 2 - r / 2) (r / 2) N +
      epsParity (r % 2) (r / 2 + 16) *
        epsParity ((r + m) % 2) (r / 2 + 16 + ((r + m) / 2 - r / 2)) *
        resSum (patternSeq witnessA) ((r + m) / 2 - r / 2) (r / 2 + 16) N := by
  unfold resSum
  rw [pair_sum_range, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  set d := (r + m) / 2 - r / 2
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : 32 * (2 * j) + r = 2 * (32 * j + r / 2) + r % 2 := by omega
    have h2 : 32 * (2 * j) + r + m = 2 * (32 * j + (r / 2 + d)) + (r + m) % 2 := by omega
    rw [h2, h1, patternSeq_step _ _ (Nat.mod_lt _ (by decide)),
        patternSeq_step _ _ (Nat.mod_lt _ (by decide)),
        epsParity_add_mul32, epsParity_add_mul32]
    have h3 : 32 * j + (r / 2 + d) = 32 * j + r / 2 + d := by omega
    rw [h3]
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : 32 * (2 * j + 1) + r = 2 * (32 * j + (r / 2 + 16)) + r % 2 := by omega
    have h2 : 32 * (2 * j + 1) + r + m = 2 * (32 * j + (r / 2 + 16 + d)) + (r + m) % 2 := by omega
    rw [h2, h1, patternSeq_step _ _ (Nat.mod_lt _ (by decide)),
        patternSeq_step _ _ (Nat.mod_lt _ (by decide)),
        epsParity_add_mul32, epsParity_add_mul32]
    have h3 : 32 * j + (r / 2 + 16 + d) = 32 * j + (r / 2 + 16) + d := by omega
    rw [h3]
    ring

private lemma resSum_zero (r N : ℕ) :
    resSum (patternSeq witnessA) 0 r N = (N : ℝ) := by
  unfold resSum
  simp [patternSeq_witnessA_mul_self]

private lemma resSum_succ_sub (m r N : ℕ) :
    |resSum (patternSeq witnessA) m r (N + 1) - resSum (patternSeq witnessA) m r N| ≤ 1 := by
  unfold resSum
  rw [Finset.sum_range_succ, add_sub_cancel_left, abs_mul,
      patternSeq_witnessA_abs, patternSeq_witnessA_abs, mul_one]

/-- Discrepancy `err r N = resSum a 1 r N - N * limVal 1 r`. -/
private def err1 (r N : ℕ) : ℝ :=
  resSum (patternSeq witnessA) 1 r N - (N : ℝ) * limVal 1 r

private lemma err1_zero (r : ℕ) : err1 r 0 = 0 := by
  simp [err1, resSum]

private lemma err1_succ_diff (r N : ℕ) : |err1 r (N + 1) - err1 r N| ≤ 2 := by
  have h : err1 r (N + 1) - err1 r N =
      (resSum (patternSeq witnessA) 1 r (N + 1) - resSum (patternSeq witnessA) 1 r N) - limVal 1 r := by
    unfold err1; push_cast; ring
  rw [h]
  calc
    |(resSum (patternSeq witnessA) 1 r (N + 1) - resSum (patternSeq witnessA) 1 r N) - limVal 1 r|
        ≤ |resSum (patternSeq witnessA) 1 r (N + 1) - resSum (patternSeq witnessA) 1 r N| + |limVal 1 r| :=
          abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (resSum_succ_sub 1 r N) (limValInt_abs_le_one 1 r)
    _ = 2 := by norm_num

private lemma err1_two_mul_even (r N : ℕ) (hr : r < 32) (he : r % 2 = 0) :
    err1 r (2 * N) = 0 := by
  unfold err1
  have hd : (r + 1) / 2 - r / 2 = 0 := by omega
  have hrec := resSum_two_mul 1 r N
  have hlim := limVal_rec 1 r hr
  rw [hd, resSum_zero, resSum_zero] at hrec
  rw [hd] at hlim
  have hl0 : ∀ x, limVal 0 x = 1 := fun _ => by simp [limVal, limValInt]
  rw [hl0, hl0] at hlim
  push_cast
  linear_combination hrec - (N : ℝ) * hlim

private lemma err1_even_bound (r N : ℕ) (hr : r < 32) (he : r % 2 = 0) :
    |err1 r N| ≤ 2 := by
  rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, err1_two_mul_even r k hr he]; norm_num
  · have h0 := err1_two_mul_even r k hr he
    have hd := err1_succ_diff r (2 * k)
    rw [h0, sub_zero] at hd
    exact hd

private lemma err1_two_mul_odd (r N : ℕ) (hr : r < 32) (ho : r % 2 = 1) :
    |err1 r (2 * N)| ≤ |err1 (r / 2) N| + |err1 (r / 2 + 16) N| := by
  have hd : (r + 1) / 2 - r / 2 = 1 := by omega
  have hrec := resSum_two_mul 1 r N
  have hlim := limVal_rec 1 r hr
  rw [hd] at hrec hlim
  have herr : err1 r (2 * N) =
      epsParity (r % 2) (r / 2) * epsParity ((r + 1) % 2) (r / 2 + 1) * err1 (r / 2) N +
      epsParity (r % 2) (r / 2 + 16) * epsParity ((r + 1) % 2) (r / 2 + 16 + 1) * err1 (r / 2 + 16) N := by
    unfold err1
    push_cast
    linear_combination hrec - (N : ℝ) * hlim
  rw [herr]
  calc
    |epsParity (r % 2) (r / 2) * epsParity ((r + 1) % 2) (r / 2 + 1) * err1 (r / 2) N +
      epsParity (r % 2) (r / 2 + 16) * epsParity ((r + 1) % 2) (r / 2 + 16 + 1) * err1 (r / 2 + 16) N|
      ≤ |epsParity (r % 2) (r / 2) * epsParity ((r + 1) % 2) (r / 2 + 1) * err1 (r / 2) N| +
        |epsParity (r % 2) (r / 2 + 16) * epsParity ((r + 1) % 2) (r / 2 + 16 + 1) * err1 (r / 2 + 16) N| :=
          abs_add_le _ _
    _ = |err1 (r / 2) N| + |err1 (r / 2 + 16) N| := by
          simp [abs_mul, epsParity_abs_eq_one]

private lemma err1_odd_step {r : ℕ} {B : ℝ} (hr : r < 32) (ho : r % 2 = 1)
    (h1 : ∀ N, |err1 (r / 2) N| ≤ B) (h2 : ∀ N, |err1 (r / 2 + 16) N| ≤ B) :
    ∀ N, |err1 r N| ≤ 2 * B + 2 := by
  intro N
  rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]
    have := err1_two_mul_odd r k hr ho
    linarith [h1 k, h2 k]
  · have h2k := err1_two_mul_odd r k hr ho
    have hdiff := err1_succ_diff r (2 * k)
    have htri : |err1 r (2 * k + 1)| ≤ |err1 r (2 * k + 1) - err1 r (2 * k)| + |err1 r (2 * k)| := by
      have := abs_add_le (err1 r (2 * k + 1) - err1 r (2 * k)) (err1 r (2 * k))
      simpa using this
    linarith [h1 k, h2 k]

private lemma err1_mod4_eq1 (r N : ℕ) (hr : r < 32) (hm : r % 4 = 1) : |err1 r N| ≤ 6 := by
  have := err1_odd_step (r := r) (B := 2) hr (by omega)
    (fun k => err1_even_bound (r / 2) k (by omega) (by omega))
    (fun k => err1_even_bound (r / 2 + 16) k (by omega) (by omega)) N
  linarith

private lemma err1_mod8_eq3 (r N : ℕ) (hr : r < 32) (hm : r % 8 = 3) : |err1 r N| ≤ 14 := by
  have := err1_odd_step (r := r) (B := 6) hr (by omega)
    (fun k => err1_mod4_eq1 (r / 2) k (by omega) (by omega))
    (fun k => err1_mod4_eq1 (r / 2 + 16) k (by omega) (by omega)) N
  linarith

private lemma err1_mod16_eq7 (r N : ℕ) (hr : r < 32) (hm : r % 16 = 7) : |err1 r N| ≤ 30 := by
  have := err1_odd_step (r := r) (B := 14) hr (by omega)
    (fun k => err1_mod8_eq3 (r / 2) k (by omega) (by omega))
    (fun k => err1_mod8_eq3 (r / 2 + 16) k (by omega) (by omega)) N
  linarith

private lemma err1_15_bound (N : ℕ) : |err1 15 N| ≤ 62 := by
  have := err1_odd_step (r := 15) (B := 30) (by decide) (by decide)
    (fun k => err1_mod16_eq7 7 k (by decide) (by decide))
    (fun k => err1_mod16_eq7 23 k (by decide) (by decide)) N
  linarith

private lemma sqrt_rec_bound {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h0 : f 0 = 0)
    (he : ∀ k, |f (2 * k)| ≤ C + |f k|) (ho : ∀ k, |f (2 * k + 1)| ≤ C + |f k|) :
    ∀ N : ℕ, |f N| ≤ 4 * C * Real.sqrt N := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    cases N with
    | zero => simp [h0]
    | succ N =>
      rcases Nat.even_or_odd (N + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hkpos : 1 ≤ k := by omega
        have hklt : k < N + 1 := by omega
        rw [hk, ← two_mul]
        have hstep := he k
        have hih := ih k hklt
        have hsq1 : (1 : ℝ) ≤ Real.sqrt k := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hkpos)
        have hsq2 : Real.sqrt ↑(2 * k) = Real.sqrt 2 * Real.sqrt (k : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
        have h4s2 : (5 : ℝ) ≤ 4 * Real.sqrt 2 := by
          have : (25 : ℝ) ≤ (4 * Real.sqrt 2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 2]
        rw [hsq2]
        have hgap : (1 : ℝ) ≤ (4 * Real.sqrt 2 - 4) * Real.sqrt (k : ℝ) := by nlinarith [hsq1, h4s2]
        have hgapC : C ≤ C * ((4 * Real.sqrt 2 - 4) * Real.sqrt (k : ℝ)) := by nlinarith [hC, hgap]
        linarith [hstep, hih, hgapC]
      · cases k with
        | zero =>
          have hN0 : N + 1 = 1 := by omega
          rw [hN0]
          have := ho 0
          simp [h0] at this
          simp only [Nat.cast_one, Real.sqrt_one, mul_one]
          linarith
        | succ k =>
          have hkpos : 1 ≤ k + 1 := by omega
          have hklt : k + 1 < N + 1 := by omega
          rw [hk]
          have hstep := ho (k + 1)
          have hih := ih (k + 1) hklt
          have hsq1 : (1 : ℝ) ≤ Real.sqrt ↑(k + 1) := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (by exact_mod_cast hkpos)
          have hsqle : Real.sqrt ↑(2 * (k + 1)) ≤ Real.sqrt ↑(2 * (k + 1) + 1) :=
            Real.sqrt_le_sqrt (by exact_mod_cast (show 2 * (k + 1) ≤ 2 * (k + 1) + 1 by omega))
          have hsq2 : Real.sqrt ↑(2 * (k + 1)) = Real.sqrt 2 * Real.sqrt ↑(k + 1) := by
            rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
          have h4s2 : (5 : ℝ) ≤ 4 * Real.sqrt 2 := by
            have : (25 : ℝ) ≤ (4 * Real.sqrt 2) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg 2]
          have hgap : (1 : ℝ) ≤ (4 * Real.sqrt 2 - 4) * Real.sqrt ↑(k + 1) := by nlinarith [hsq1, h4s2]
          have hgapC : C ≤ C * ((4 * Real.sqrt 2 - 4) * Real.sqrt ↑(k + 1)) := by nlinarith [hC, hgap]
          have hmono : 4 * C * Real.sqrt ↑(2 * (k + 1)) ≤ 4 * C * Real.sqrt ↑(2 * (k + 1) + 1) := by
            nlinarith [hC, hsqle]
          rw [hsq2] at hmono
          linarith [hstep, hih, hgapC, hmono]

private lemma err1_31_bound (N : ℕ) : |err1 31 N| ≤ 256 * Real.sqrt N := by
  have h := sqrt_rec_bound (f := err1 31) (C := 64) (by norm_num) (err1_zero 31)
    (fun k => by
      have h2 := err1_two_mul_odd 31 k (by decide) (by decide)
      have h15 := err1_15_bound k
      linarith)
    (fun k => by
      have h2 := err1_two_mul_odd 31 k (by decide) (by decide)
      have h15 := err1_15_bound k
      have hd := err1_succ_diff 31 (2 * k)
      have htri : |err1 31 (2 * k + 1)| ≤ |err1 31 (2 * k + 1) - err1 31 (2 * k)| + |err1 31 (2 * k)| := by
        have := abs_add_le (err1 31 (2 * k + 1) - err1 31 (2 * k)) (err1 31 (2 * k))
        simpa using this
      linarith) N
  linarith

private lemma err1_all_bound (r N : ℕ) (hr : r < 32) :
    |err1 r N| ≤ 256 * Real.sqrt N + 62 := by
  have hsn : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  by_cases h0 : r % 2 = 0
  · linarith [err1_even_bound r N hr h0]
  · by_cases h1 : r % 4 = 1
    · linarith [err1_mod4_eq1 r N hr h1]
    · by_cases h2 : r % 8 = 3
      · linarith [err1_mod8_eq3 r N hr h2]
      · by_cases h3 : r % 16 = 7
        · linarith [err1_mod16_eq7 r N hr h3]
        · have h15or31 : r = 15 ∨ r = 31 := by omega
          rcases h15or31 with rfl | rfl
          · linarith [err1_15_bound N]
          · linarith [err1_31_bound N]

private lemma tendsto_inv_sqrt :
    Tendsto (fun N : ℕ => 1 / Real.sqrt (N : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (1 / ε ^ 2) + 1, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hgt : (1 / ε ^ 2 : ℝ) < (N : ℝ) := by
    have h1 : (Nat.ceil (1 / ε ^ 2) : ℝ) < (N : ℝ) := by exact_mod_cast (show Nat.ceil (1 / ε ^ 2) < N by omega)
    linarith [Nat.le_ceil (1 / ε ^ 2)]
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hgt
  have hsq : (1 / ε) < Real.sqrt (N : ℝ) := by
    have hsq1 : (1 / ε) ^ 2 < (Real.sqrt (N : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hNpos.le, div_pow, one_pow]
      exact hgt
    nlinarith [Real.sqrt_nonneg (N : ℝ), div_pos one_pos hε]
  have hspos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  rw [div_lt_iff₀ hspos]
  have hmul := mul_lt_mul_of_pos_left hsq hε
  field_simp at hmul
  linarith

private lemma resSum_tendsto_one (r : ℕ) (hr : r < 32) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) * resSum (patternSeq witnessA) 1 r N)
      atTop (nhds (limVal 1 r)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : Tendsto (fun N : ℕ => 256 * (1 / Real.sqrt (N : ℝ)) + 62 * (1 / (N : ℝ)))
      atTop (nhds (256 * 0 + 62 * 0)) :=
    (tendsto_inv_sqrt.const_mul 256).add
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 62)
  rw [mul_zero, mul_zero, add_zero] at hbound
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [Real.norm_eq_abs]
  have heq : (1 / (N : ℝ)) * resSum (patternSeq witnessA) 1 r N - limVal 1 r =
      err1 r N / (N : ℝ) := by
    unfold err1
    field_simp
  rw [heq, abs_div, abs_of_pos hNpos]
  have hb := err1_all_bound r N hr
  have hsqrt : Real.sqrt (N : ℝ) / (N : ℝ) = 1 / Real.sqrt (N : ℝ) := by
    have hspos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    field_simp
    rw [Real.sq_sqrt hNpos.le]
  calc
    |err1 r N| / (N : ℝ) ≤ (256 * Real.sqrt (N : ℝ) + 62) / (N : ℝ) :=
      div_le_div_of_nonneg_right hb hNpos.le
    _ = 256 * (Real.sqrt (N : ℝ) / (N : ℝ)) + 62 * (1 / (N : ℝ)) := by ring
    _ = 256 * (1 / Real.sqrt (N : ℝ)) + 62 * (1 / (N : ℝ)) := by rw [hsqrt]

private lemma resSum_tendsto (m : ℕ) : ∀ r < 32,
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) * resSum (patternSeq witnessA) m r N)
      atTop (nhds (limVal m r)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro r hr
    cases m with
    | zero =>
      have : limVal 0 r = 1 := by simp [limVal, limValInt]
      rw [this]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      have hNne : (N : ℝ) ≠ 0 := by positivity
      rw [resSum_zero]
      field_simp
    | succ m =>
      cases m with
      | zero => exact resSum_tendsto_one r hr
      | succ m =>
        set mm := m + 2
        set d := (r + mm) / 2 - r / 2
        have hdlt : d < mm := by omega
        have h1 := ih d hdlt (r / 2) (by omega)
        have h2 := ih d hdlt (r / 2 + 16) (by omega)
        set c1 := epsParity (r % 2) (r / 2) * epsParity ((r + mm) % 2) (r / 2 + d)
        set c2 := epsParity (r % 2) (r / 2 + 16) * epsParity ((r + mm) % 2) (r / 2 + 16 + d)
        have hlim2 : Tendsto (fun k : ℕ =>
            (1 / 2 : ℝ) * (c1 * ((1 / (k : ℝ)) * resSum (patternSeq witnessA) d (r / 2) k) +
              c2 * ((1 / (k : ℝ)) * resSum (patternSeq witnessA) d (r / 2 + 16) k)))
            atTop (nhds (limVal mm r)) := by
          have hc := ((h1.const_mul c1).add (h2.const_mul c2)).const_mul (1 / 2 : ℝ)
          have hval : (1 / 2 : ℝ) * (c1 * limVal d (r / 2) + c2 * limVal d (r / 2 + 16)) = limVal mm r := by
            have := limVal_rec mm r hr
            linarith
          rwa [hval] at hc
        have hdiv2 : Tendsto (fun N : ℕ => N / 2) atTop atTop := by
          rw [tendsto_atTop_atTop]
          intro b
          exact ⟨2 * b, fun n hn => by omega⟩
        have hcomp := hlim2.comp hdiv2
        -- Compare `(1 / N) * resSum mm r N` with the `k = N / 2` expression!
        have hratio : Tendsto (fun N : ℕ => ((2 * (N / 2) : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 1) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
            (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
          filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
          have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
          rw [Real.norm_eq_abs]
          have hsub : ((2 * (N / 2) : ℕ) : ℝ) / (N : ℝ) - 1 = -((N % 2 : ℕ) : ℝ) / (N : ℝ) := by
            have hdiv : (N : ℝ) = ((2 * (N / 2) : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by
              exact_mod_cast (Nat.div_add_mod N 2).symm
            field_simp
            linarith
          rw [hsub, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hNpos]
          have hle : ((N % 2 : ℕ) : ℝ) ≤ 1 := by
            exact_mod_cast (show N % 2 ≤ 1 by omega)
          exact div_le_div_of_nonneg_right hle hNpos.le
        have hmain := hratio.mul hcomp
        rw [one_mul] at hmain
        have htail : Tendsto (fun N : ℕ =>
            (1 / (N : ℝ)) * (resSum (patternSeq witnessA) mm r N -
              resSum (patternSeq witnessA) mm r (2 * (N / 2)))) atTop (nhds 0) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
            (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
          filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
          have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
          rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
          have hdiff : |resSum (patternSeq witnessA) mm r N -
              resSum (patternSeq witnessA) mm r (2 * (N / 2))| ≤ 1 := by
            rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · have : 2 * ((k + k) / 2) = k + k := by omega
              rw [this, sub_self, abs_zero]; norm_num
            · have : 2 * ((2 * k + 1) / 2) = 2 * k := by omega
              rw [this]
              exact resSum_succ_sub mm r (2 * k)
          calc
            1 / (N : ℝ) * |resSum (patternSeq witnessA) mm r N -
                resSum (patternSeq witnessA) mm r (2 * (N / 2))|
              ≤ 1 / (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hdiff (by positivity)
            _ = 1 / (N : ℝ) := mul_one _
        have htot := hmain.add htail
        rw [add_zero] at htot
        refine htot.congr' ?_
        filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
        have hNne : (N : ℝ) ≠ 0 := by positivity
        have hkne : ((N / 2 : ℕ) : ℝ) ≠ 0 := by
          have : 0 < N / 2 := by omega
          positivity
        change (((2 * (N / 2) : ℕ) : ℝ) / (N : ℝ)) *
            ((1 / 2 : ℝ) * (c1 * ((1 / ((N / 2 : ℕ) : ℝ)) * resSum (patternSeq witnessA) d (r / 2) (N / 2)) +
              c2 * ((1 / ((N / 2 : ℕ) : ℝ)) * resSum (patternSeq witnessA) d (r / 2 + 16) (N / 2)))) +
            (1 / (N : ℝ)) * (resSum (patternSeq witnessA) mm r N -
              resSum (patternSeq witnessA) mm r (2 * (N / 2))) =
          (1 / (N : ℝ)) * resSum (patternSeq witnessA) mm r N
        have h2m := resSum_two_mul mm r (N / 2)
        have hmul : (((2 * (N / 2) : ℕ) : ℝ) / (N : ℝ)) *
            ((1 / 2 : ℝ) * (c1 * ((1 / ((N / 2 : ℕ) : ℝ)) * resSum (patternSeq witnessA) d (r / 2) (N / 2)) +
              c2 * ((1 / ((N / 2 : ℕ) : ℝ)) * resSum (patternSeq witnessA) d (r / 2 + 16) (N / 2)))) =
            (1 / (N : ℝ)) * resSum (patternSeq witnessA) mm r (2 * (N / 2)) := by
          rw [h2m]
          push_cast
          field_simp
          ring
        rw [hmul]
        ring

private lemma sum_range_32_mul (f : ℕ → ℝ) (K : ℕ) :
    ∑ n ∈ Finset.range (32 * K), f n =
      ∑ r ∈ Finset.range 32, ∑ k ∈ Finset.range K, f (32 * k + r) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => (Finset.sum_range_succ _ K).symm

private lemma witnessA_noncorrelated_impl : Noncorrelated (patternSeq witnessA) := by
  intro m hm
  set f : ℕ → ℝ := fun n => patternSeq witnessA n * patternSeq witnessA (n + m)
  have hf_abs : ∀ n, |f n| = 1 := fun n => by
    simp [f, abs_mul, patternSeq_witnessA_abs]
  have hsum_lim : Tendsto (fun K : ℕ =>
      (1 / 32 : ℝ) * ∑ r ∈ Finset.range 32,
        ((1 / (K : ℝ)) * resSum (patternSeq witnessA) m r K))
      atTop (nhds 0) := by
    have h1 := tendsto_finsetSum (Finset.range 32) (fun r hr =>
      resSum_tendsto m r (Finset.mem_range.mp hr))
    have h2 := h1.const_mul (1 / 32 : ℝ)
    rw [limValInt_sum_zero m hm, mul_zero] at h2
    exact h2
  have hdiv32 : Tendsto (fun N : ℕ => N / 32) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨32 * b, fun n hn => by omega⟩
  have hcomp := hsum_lim.comp hdiv32
  have hratio : Tendsto (fun N : ℕ => ((32 * (N / 32) : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h32 : Tendsto (fun N : ℕ => (32 : ℝ) * (1 / (N : ℝ))) atTop (nhds (32 * 0)) :=
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 32
    rw [mul_zero] at h32
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h32
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [Real.norm_eq_abs]
    have hsub : ((32 * (N / 32) : ℕ) : ℝ) / (N : ℝ) - 1 = -((N % 32 : ℕ) : ℝ) / (N : ℝ) := by
      have hdiv : (N : ℝ) = ((32 * (N / 32) : ℕ) : ℝ) + ((N % 32 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod N 32).symm
      field_simp
      linarith
    rw [hsub, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hNpos]
    have hle : ((N % 32 : ℕ) : ℝ) ≤ 32 := by
      exact_mod_cast (show N % 32 ≤ 32 by omega)
    calc
      ((N % 32 : ℕ) : ℝ) / (N : ℝ) ≤ 32 / (N : ℝ) := div_le_div_of_nonneg_right hle hNpos.le
      _ = 32 * (1 / (N : ℝ)) := by ring
  have hmain := hratio.mul hcomp
  rw [mul_zero] at hmain
  have htail : Tendsto (fun N : ℕ =>
      (1 / (N : ℝ)) * (∑ n ∈ Finset.range N, f n - ∑ n ∈ Finset.range (32 * (N / 32)), f n))
      atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h32 : Tendsto (fun N : ℕ => (32 : ℝ) * (1 / (N : ℝ))) atTop (nhds (32 * 0)) :=
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 32
    rw [mul_zero] at h32
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h32
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
    have hrem : ∑ n ∈ Finset.range N, f n - ∑ n ∈ Finset.range (32 * (N / 32)), f n =
        ∑ i ∈ Finset.range (N % 32), f (32 * (N / 32) + i) := by
      have hNeq : N = 32 * (N / 32) + N % 32 := (Nat.div_add_mod N 32).symm
      conv_lhs => arg 1; rw [hNeq, Finset.sum_range_add]
      ring
    rw [hrem]
    have habs : |∑ i ∈ Finset.range (N % 32), f (32 * (N / 32) + i)| ≤ 32 := by
      calc
        |∑ i ∈ Finset.range (N % 32), f (32 * (N / 32) + i)|
          ≤ ∑ i ∈ Finset.range (N % 32), |f (32 * (N / 32) + i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ((N % 32 : ℕ) : ℝ) := by simp [hf_abs]
        _ ≤ 32 := by exact_mod_cast (show N % 32 ≤ 32 by omega)
    calc
      1 / (N : ℝ) * |∑ i ∈ Finset.range (N % 32), f (32 * (N / 32) + i)|
        ≤ 1 / (N : ℝ) * 32 := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = 32 * (1 / (N : ℝ)) := by ring
  have htot := hmain.add htail
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop (32 : ℕ)] with N hN
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hKne : ((N / 32 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < N / 32 := by omega
    positivity
  change (((32 * (N / 32) : ℕ) : ℝ) / (N : ℝ)) *
      ((1 / 32 : ℝ) * ∑ r ∈ Finset.range 32,
        ((1 / ((N / 32 : ℕ) : ℝ)) * resSum (patternSeq witnessA) m r (N / 32))) +
      (1 / (N : ℝ)) * (∑ n ∈ Finset.range N, f n - ∑ n ∈ Finset.range (32 * (N / 32)), f n) =
    (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, f n
  have hfold : ∑ r ∈ Finset.range 32,
      ((1 / ((N / 32 : ℕ) : ℝ)) * resSum (patternSeq witnessA) m r (N / 32)) =
      (1 / ((N / 32 : ℕ) : ℝ)) * ∑ n ∈ Finset.range (32 * (N / 32)), f n := by
    rw [← Finset.mul_sum, sum_range_32_mul f (N / 32)]
    rfl
  rw [hfold]
  push_cast
  field_simp
  ring

private lemma not_conjecture_1_1_of_witness (A : Finset (List ℕ))
    (hA : BeginsEndsWithOne A)
    (hnc : Noncorrelated (patternSeq A))
    (hfail : ¬ (2 ≤ maxLen A ∧ ContainsAllOneStarOne A (maxLen A))) :
    ¬ (∀ (B : Finset (List ℕ)), BeginsEndsWithOne B →
        Noncorrelated (patternSeq B) →
        2 ≤ maxLen B ∧ ContainsAllOneStarOne B (maxLen B)) :=
  fun hconj => hfail (hconj A hA hnc)

end Internal

/-- C1: The counterexample set `witnessA` has cardinality 12. -/
theorem witnessA_card : witnessA.card = 12 := by
  decide

/-- C2: Every word in `witnessA` is a binary word over `{0, 1}` beginning and ending with `1`. -/
theorem witnessA_beginsEndsWithOne : BeginsEndsWithOne witnessA :=
  witnessA_beginsEndsWithOne_impl

/-- C3: The longest word in `witnessA` has length 6. -/
theorem witnessA_maxLen : maxLen witnessA = 6 :=
  witnessA_maxLen_impl

/-- C4: `witnessA` does not contain all words of the form `1{0,1}^4 1`. -/
theorem witnessA_not_containsAll : ¬ ContainsAllOneStarOne witnessA 6 :=
  witnessA_not_containsAll_impl

/-- C5: Even-step dilation invariance `a(2n) = a(n)` for `a = patternSeq witnessA`. -/
theorem patternSeq_witnessA_even (n : ℕ) :
    patternSeq witnessA (2 * n) = patternSeq witnessA n :=
  patternSeq_witnessA_even_impl n

/-- C6: Odd-step 32-periodic multiplier recurrence `a(2n + 1) = eps n * a(n)`. -/
theorem patternSeq_witnessA_odd (n : ℕ) :
    patternSeq witnessA (2 * n + 1) = eps n * patternSeq witnessA n :=
  patternSeq_witnessA_odd_impl n

/-- C7: Exact residue-class correlation limits along every progression `32k + r` (`r < 32`). -/
theorem witnessA_resSum_tendsto (m r : ℕ) (hr : r < 32) :
    Filter.Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) * resSum (patternSeq witnessA) m r N)
      Filter.atTop (nhds (limVal m r)) :=
  resSum_tendsto m r hr

/-- C8: For every shift `m ≥ 1`, the 32 residue-class limits sum to `0`. -/
theorem limVal_sum_zero (m : ℕ) (hm : 1 ≤ m) :
    (Finset.range 32).sum (fun r => limVal m r) = 0 :=
  limValInt_sum_zero m hm

/-- C9: The binary pattern sequence `patternSeq witnessA` is noncorrelated. -/
theorem witnessA_noncorrelated : Noncorrelated (patternSeq witnessA) :=
  witnessA_noncorrelated_impl

/-- C10: Disproof of Konieczny's Conjecture 1.1 (`arXiv:1905.03283v3`). -/
theorem not_conjecture_1_1 :
    ¬ (∀ (A : Finset (List ℕ)), BeginsEndsWithOne A →
        Noncorrelated (patternSeq A) →
        2 ≤ maxLen A ∧ ContainsAllOneStarOne A (maxLen A)) :=
  not_conjecture_1_1_of_witness witnessA witnessA_beginsEndsWithOne witnessA_noncorrelated
    (fun ⟨_, hall⟩ => witnessA_not_containsAll (by rwa [witnessA_maxLen] at hall))

end KoniecznyDisproof
