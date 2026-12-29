module

public import RFT31AmplitudeStatement
public import RFT31PeelTwist

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Amplitude

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {a s : ℕ} {ρ u ω : ℂ} {v x : ZMod n → ℂ}

theorem cut_sum {ι : Type} {δ : ℂ} (S : Finset ι) (f : ι → ℂ)
    (h : ∀ j ∈ S, cut ρ δ (f j)) :
    cut ρ δ (∑ j ∈ S, f j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact cut.zero _ _
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem ordinary_mem (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) (hv : fixedOrder v (3 ^ (s+1))) :
    ordinary v ∈ palette ρ :=
  (palette ρ).sum_mem fun j _ => roots_mem hρ (hv.2 j)

theorem alternating_mem (hρ : IsPrimitiveRoot ρ (3 ^ (s+1)))
    (hv : fixedOrder v (3 ^ (s+1))) : alternating v ∈ palette ρ :=
  (palette ρ).sum_mem fun j _ =>
    (palette ρ).mul_mem ((palette ρ).pow_mem ((palette ρ).neg_mem (palette ρ).one_mem) j.val)
      (roots_mem hρ (hv.2 j))

theorem even_cut (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) (hv : fixedOrder v (3 ^ (s+1))) :
    cut ρ 2 (alternating v - ordinary v) := by
  have ho : cut ρ 2 ((-1 : ℂ)-1) := by
    rw [show (-1 : ℂ)-1 = -2 by ring]
    exact (cut.self _ _).neg
  rw [ordinary, alternating, ← Finset.sum_sub_distrib]
  apply cut_sum
  intro j _
  have hh := cut.pow ((palette ρ).neg_mem (palette ρ).one_mem) ho j.val
  rw [show (-1 : ℂ)^j.val * v j - v j = ((-1 : ℂ)^j.val-1)*v j by ring]
  exact hh.mul (roots_mem hρ (hv.2 j))

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Amplitude
