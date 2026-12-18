/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KoniecznyDisproof

/-!
# Axiom Verification (`KoniecznyDisproof.Verify`)

Audits every public proved theorem in `KoniecznyDisproof` (all 10 compared declarations
matching `Challenge.lean`) via `#print axioms`, verifying only the standard axioms
`{propext, Classical.choice, Quot.sound}` with zero `sorry` and zero `native_decide`.
-/

#print axioms KoniecznyDisproof.witnessA_card
#print axioms KoniecznyDisproof.witnessA_beginsEndsWithOne
#print axioms KoniecznyDisproof.witnessA_maxLen
#print axioms KoniecznyDisproof.witnessA_not_containsAll
#print axioms KoniecznyDisproof.patternSeq_witnessA_even
#print axioms KoniecznyDisproof.patternSeq_witnessA_odd
#print axioms KoniecznyDisproof.witnessA_resSum_tendsto
#print axioms KoniecznyDisproof.limVal_sum_zero
#print axioms KoniecznyDisproof.witnessA_noncorrelated
#print axioms KoniecznyDisproof.not_conjecture_1_1
