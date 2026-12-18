/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge

/-!
# Definition Tests and Hypothesis-Satisfiability Witnesses (`KoniecznyDisproof.Sanity`)

Standalone tests against `Challenge.lean` (zero extra imports):
* Hypothesis-satisfiability witnesses for all six binder-bearing compared theorems
  (`witnessA_beginsEndsWithOne`, `patternSeq_witnessA_even`, `patternSeq_witnessA_odd`,
  `witnessA_resSum_tendsto`, `limVal_sum_zero`, and `witnessA_noncorrelated`).
* Affirmative and negative tests covering all 16 project-local specification definitions
  in `Challenge.lean`, including overlapping factor counts, leading-zero padding,
  the Rudin-Shapiro shape check, and correlation failure on the empty pattern set.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace KoniecznyDisproof.Sanity

open KoniecznyDisproof

/-! ### Hypothesis-Satisfiability Witnesses -/

/-- Hypothesis-satisfiability witness for `witnessA_beginsEndsWithOne`. -/
theorem witnessA_beginsEndsWithOne_nonvacuous :
    ∃ (v : List ℕ) (_ : v ∈ witnessA), True :=
  ⟨[1, 0, 1, 0, 0, 1], by decide, trivial⟩

/-- Hypothesis-satisfiability witness for `patternSeq_witnessA_even`. -/
theorem patternSeq_witnessA_even_nonvacuous :
    ∃ (_n : ℕ), True :=
  ⟨0, trivial⟩

/-- Hypothesis-satisfiability witness for `patternSeq_witnessA_odd`. -/
theorem patternSeq_witnessA_odd_nonvacuous :
    ∃ (_n : ℕ), True :=
  ⟨0, trivial⟩

/-- Hypothesis-satisfiability witness for `witnessA_resSum_tendsto`. -/
theorem witnessA_resSum_tendsto_nonvacuous :
    ∃ (_m : ℕ) (r : ℕ) (_ : r < 32), True :=
  ⟨0, 0, by decide, trivial⟩

/-- Hypothesis-satisfiability witness for `limVal_sum_zero`. -/
theorem limVal_sum_zero_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m), True :=
  ⟨1, by decide, trivial⟩

/-- Hypothesis-satisfiability witness for `witnessA_noncorrelated`. -/
theorem witnessA_noncorrelated_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m), True :=
  ⟨1, by decide, trivial⟩

/-! ### Affirmative and Negative Tests Covering All 16 Definitions -/

theorem sanity_pos_bitsLE_six : bitsLE 6 6 = [0, 1, 1] := rfl
theorem sanity_neg_bitsLE_six : bitsLE 6 6 ≠ [1, 1, 0] := by decide

theorem sanity_pos_binExpansion_six : binExpansion 6 = [1, 1, 0] := rfl
theorem sanity_neg_binExpansion_six : binExpansion 6 ≠ [0, 1, 1] := by decide

theorem sanity_pos_factorCount_overlap : factorCount [1, 1] [1, 1, 1] = 2 := rfl
theorem sanity_neg_factorCount_overlap : factorCount [1, 1] [1, 1, 1] ≠ 1 := by decide

theorem sanity_pos_patternCount_zeroPad : patternCount [0, 1] 1 = 1 := rfl
theorem sanity_neg_patternCount_zeroPad : patternCount [0, 1] 0 ≠ 1 := by decide

theorem sanity_pos_patternSeq_empty : patternSeq ∅ 5 = 1 := by
  simp [patternSeq]

theorem sanity_neg_patternSeq_singleton :
    patternSeq ({[1]} : Finset (List ℕ)) 1 ≠ 1 := by
  have hc : patternCount [1] 1 = 1 := rfl
  rw [patternSeq, Finset.sum_singleton, hc, pow_one]
  exact ne_of_lt (neg_lt_self (zero_lt_one : (0 : ℝ) < 1))

theorem sanity_pos_noncorrelated_zero : Noncorrelated (fun _ => 0) := by
  intro m _
  have h : (fun N : ℕ => (1 / (N : ℝ)) *
      (Finset.range N).sum (fun _ => (0 : ℝ) * 0)) = fun _ => 0 := by
    funext N
    simp
  rw [h]
  exact tendsto_const_nhds

theorem sanity_neg_noncorrelated_empty : ¬ Noncorrelated (patternSeq ∅) := by
  intro hnc
  have h0 := hnc 1 (le_refl 1)
  have h1 : Filter.Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        (Finset.range N).sum (fun n => patternSeq ∅ n * patternSeq ∅ (n + 1)))
      Filter.atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with N hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    simp only [patternSeq, Finset.sum_empty, pow_zero, mul_one,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact (one_div_mul_cancel hNne).symm
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

theorem sanity_pos_beginsEndsWithOne_rudinShapiro :
    BeginsEndsWithOne ({[1, 1]} : Finset (List ℕ)) := by
  intro v hv
  rw [Finset.mem_singleton] at hv
  subst hv
  refine ⟨?_, rfl, rfl⟩
  intro d hd
  simp at hd
  omega

theorem sanity_neg_beginsEndsWithOne_endsZero :
    ¬ BeginsEndsWithOne ({[1, 0]} : Finset (List ℕ)) := by
  intro h
  have hmem := (h [1, 0] (Finset.mem_singleton_self _)).2.2
  exact absurd hmem (by decide)

theorem sanity_pos_maxLen_rudinShapiro :
    maxLen ({[1, 1]} : Finset (List ℕ)) = 2 := by
  simp [maxLen]

theorem sanity_neg_maxLen_rudinShapiro :
    maxLen ({[1, 1]} : Finset (List ℕ)) ≠ 3 := by
  simp [maxLen]

theorem sanity_pos_containsAll_rudinShapiro :
    ContainsAllOneStarOne ({[1, 1]} : Finset (List ℕ)) 2 := by
  intro u hu _
  cases u with
  | nil => simp
  | cons x xs => simp at hu

theorem sanity_neg_containsAll_missing :
    ¬ ContainsAllOneStarOne ({[1, 0, 1]} : Finset (List ℕ)) 3 := by
  intro h
  have hmem : (1 :: [1] ++ [1]) ∈ ({[1, 0, 1]} : Finset (List ℕ)) :=
    h [1] rfl (by intro d hd; simp at hd; omega)
  revert hmem
  decide

theorem sanity_pos_witnessA_mem : [1, 0, 1, 0, 0, 1] ∈ witnessA := by decide
theorem sanity_neg_witnessA_not_mem : ¬ ([1, 0, 0, 0, 0, 1] ∈ witnessA) := by decide

theorem sanity_pos_epsBitVal_eight : epsBitVal 8 = 1 := rfl
theorem sanity_neg_epsBitVal_zero : epsBitVal 0 ≠ 1 := by decide

theorem sanity_pos_epsInt_zero : epsInt 0 = 1 := rfl
theorem sanity_neg_epsInt_eight : epsInt 8 ≠ 1 := by decide

theorem sanity_pos_eps_zero : eps 0 = 1 := by
  have hb : epsInt 0 = 1 := rfl
  rw [eps, hb, Int.cast_one]

theorem sanity_neg_eps_eight : eps 8 ≠ 1 := by
  have hb : epsInt 8 = -1 := rfl
  rw [eps, hb, Int.cast_neg, Int.cast_one]
  exact ne_of_lt (neg_lt_self (zero_lt_one : (0 : ℝ) < 1))

theorem sanity_pos_limValInt_zero : limValInt 0 0 = 1 := rfl
theorem sanity_neg_limValInt_four : limValInt 4 0 ≠ 1 := by decide

theorem sanity_pos_limVal_zero : limVal 0 0 = 1 := by
  simp [limVal, limValInt]

theorem sanity_neg_limVal_four : limVal 4 0 ≠ 1 := by
  simp [limVal, limValInt]

theorem sanity_pos_resSum_zero_len : resSum (fun _ => 1) 0 0 0 = 0 := by
  simp [resSum]

theorem sanity_neg_resSum_one_len : resSum (fun _ => 1) 0 0 1 ≠ 0 := by
  simp [resSum]

end KoniecznyDisproof.Sanity
