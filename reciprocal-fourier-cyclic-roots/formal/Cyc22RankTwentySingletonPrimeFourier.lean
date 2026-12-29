module

public import Cyc22R2ActualOutputPartition

public section

/-! The literal singleton transform intake of the C22 rank-twenty r=2 argument. A supplied
nonzero delta has full prime Fourier support, and the two allowed output shores therefore omit
no base key. The projection step producing that delta from two actual rank-two relation images
is intentionally not assumed proved here. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval supportSites)

theorem c22_rank20_singleton_primeFourier_apply {K : Type*} [Field K]
    (ξ : K) (b : ZMod 11 → K) (j : ZMod 11) (hOff : ∀ x, x ≠ j → b x = 0) (y : ZMod 11) :
    fourierEval ξ b y = b j * ξ ^ (y.val * j.val) := by
  unfold fourierEval
  refine Finset.sum_eq_single_of_mem j (Finset.mem_univ j) ?_
  intro x _ hx
  rw [hOff x hx, zero_mul]

theorem c22_rank20_singleton_primeFourier_nonzero {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (b : ZMod 11 → K) (j : ZMod 11)
    (hDelta : supportSites b = {j}) (y : ZMod 11) : fourierEval ξ b y ≠ 0 := by
  have hj : b j ≠ 0 := (c22R2_mem_supportSites b j).1 (by rw [hDelta]; simp)
  have hOff (x : ZMod 11) (hx : x ≠ j) : b x = 0 := by
    classical
    by_contra h
    have hxMem := (c22R2_mem_supportSites b x).2 h
    rw [hDelta, Finset.mem_singleton] at hxMem
    exact hx hxMem
  rw [c22_rank20_singleton_primeFourier_apply ξ b j hOff y]
  exact mul_ne_zero hj (pow_ne_zero _ (hξ.ne_zero (by decide : (11 : ℕ) ≠ 0)))

/-- Both supports are the actual signed-channel supports at the same
positive root. A singleton word prevents a key being absent from both. -/
theorem c22_rank20_singleton_actual_output_union_eq_univ {K : Type*} [Field K] [CharZero K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) (a b : ZMod 11 → K) (j : ZMod 11)
    (hDelta : supportSites b = {j}) :
    c22R2PlusSupport ξ a b ∪ c22R2MinusSupport ξ a b = Finset.univ := by
  classical
  apply Finset.ext
  intro y
  refine ⟨fun _ => Finset.mem_univ y, fun _ => ?_⟩
  by_contra hMissing
  exact c22_rank20_singleton_primeFourier_nonzero hξ b j hDelta y
    (c22R2_fourier_zero_off_output_union hξ a b y hMissing).2

/-- The enclosing selected masks need not be the actual supports in the
hypotheses. They still cover every base key once the delta is supplied. -/
theorem c22_rank20_singleton_no_omitted_allowed_output {K : Type*} [Field K] [CharZero K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) (a b : ZMod 11 → K) (j : ZMod 11)
    (hDelta : supportSites b = {j}) (U V : Finset (ZMod 11))
    (hPlus : c22R2PlusSupport ξ a b ⊆ U) (hMinus : c22R2MinusSupport ξ a b ⊆ V) :
    U ∪ V = Finset.univ := by
  apply Finset.ext
  intro y
  refine ⟨fun _ => Finset.mem_univ y, fun _ => ?_⟩
  have hy : y ∈ c22R2PlusSupport ξ a b ∪ c22R2MinusSupport ξ a b := by
    simpa only [c22_rank20_singleton_actual_output_union_eq_univ hξ a b j hDelta] using
      Finset.mem_univ y
  rcases Finset.mem_union.mp hy with hp | hm
  · exact Finset.mem_union.mpr (Or.inl (hPlus hp))
  · exact Finset.mem_union.mpr (Or.inr (hMinus hm))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
