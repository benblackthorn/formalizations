/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.Cyclotomic.ComplexEmbedding
import HadamardCount.Counting.Multiscale
import HadamardCount.GramMatrix.HadamardMatrix

/-!
# Theorem 3.4

`butson_cyclotomic_bound` is Theorem 3.4. The second bound of Theorem 3.1 gives the form
`CyclotomicBound`, with the Gram condition computed in `ℚ(ζ_q)` (`cyclotomic_bound`), and
`cyclotomicBound_iff_butsonCyclotomicBound` carries it to the statement of Theorem 3.4.
-/

public section

namespace HadamardCount.Counting

/-- Theorem 3.4 with the Gram condition computed in `ℚ(ζ_q)`, from the second bound of
Theorem 3.1. -/
theorem cyclotomic_bound : CyclotomicBound :=
  cyclotomicBound_of_perRow multiscale_per_row_bound

/-- Theorem 3.4: the bound on the realizations of a Hermitian Gram matrix over `ℤ[ζ_q]`
for every `q ≥ 1`, and the bound on `BH(n, q)` for every `q ≥ 2`. -/
theorem butson_cyclotomic_bound : ButsonCyclotomicBound :=
  cyclotomicBound_iff_butsonCyclotomicBound.mp cyclotomic_bound

end HadamardCount.Counting

namespace HadamardCount.Counting.Cyclotomic

/-- For `q = 2`, the entrywise Butson Hadamard matrices coincide with `H(n)`. -/
theorem q_two_butson_ncard_eq_hadamardCount (n : ℕ) :
    (butsonHadamardMatricesEntrywise 2 n).ncard = HadamardCount.hadamardCount n :=
  (q_two_real_ncard n).trans (HadamardCount.hadamardCount_eq_ncard_signRealizations n).symm

/-- At `q = 2` and `n = 2`, there are 8 entrywise Butson Hadamard matrices. -/
theorem butsonHadamardMatricesEntrywise_two_ncard :
    (butsonHadamardMatricesEntrywise 2 2).ncard = 8 :=
  (q_two_butson_ncard_eq_hadamardCount 2).trans HadamardCount.hadamardCount_two

end HadamardCount.Counting.Cyclotomic
