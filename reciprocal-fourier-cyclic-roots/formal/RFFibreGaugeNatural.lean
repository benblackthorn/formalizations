module

import RFT41LogPresentation
public import RFFibreRebase

public section

open CyclicLocalizationFragment.LogChart renaming inv_unique → same_inverse

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open Module LocalChart Compactness Escape Decone

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {α β : Dual ℂ E} {η : I → ℂ} {S : Type*} [CommRing S] [Algebra ℂ S]

namespace Gauge

variable (b : Gauge L β) {B : Type*} [CommRing B] [Algebra ℂ B]

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem natural (f : S →ₐ[ℂ] B) (p : Normal L α η S) :
    changeNormal f (b.rebase p) = b.rebase (changeNormal f p) := by
  apply normal_unique
  apply LinearMap.ext
  intro g
  rw [change_z, rebase_z, rebase_z, map_mul, change_z, factor, factor, change_h, map_smul]

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem complex (p : Normal L α η ℂ) (g : Dual ℂ E) :
    (b.rebase p).z g = p.z g / p.z β := by
  have hh := b.inverse p
  have hn := left_ne_zero_of_mul_eq_one hh
  have he := same_inverse hh (mul_inv_cancel₀ hn)
  rw [rebase_z, he, div_eq_mul_inv, mul_comm]

end Gauge

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
