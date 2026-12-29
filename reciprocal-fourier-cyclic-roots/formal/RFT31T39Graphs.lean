module

public import RFT31T39Statement
public import RFT31AnchorMidpoint

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.T39Graph

open CyclicFibre NinthFibre RigidTrace
open CongruenceTorus (profile connected torsion)
open CongruenceTorus.Indexed (mateFibre fixedOrder controlled opposite)

variable {ξ ω : ℂ} {x y : Pair}

variable {K : Subfield ℂ} {u v : Time → ℂ} {C : ℕ}

theorem unit_of_torsion (hx : torsion u) : unitRow u := by
  intro j
  obtain ⟨r, hr, he⟩ := (hx j).exists_pow_eq_one
  exact Complex.norm_eq_one_of_pow_eq_one he hr.ne'

/-- The two interfaces keep the same unit constraints and all nonzero lags. -/
theorem mates_eq (hx : torsion u) : torsionMates u = mateFibre u := by
  ext z
  constructor
  · rintro ⟨⟨h0, _, _, h⟩, ht⟩
    exact ⟨h0, ht, h⟩
  · rintro ⟨h0, ht, h⟩
    exact ⟨⟨h0, unit_of_torsion hx, unit_of_torsion ht, h⟩, ht⟩

theorem member (hω : ω ∈ K) (hu : ∀ j, u j ∈ K) (k : Time) : profile ω u k ∈ K :=
  K.sum_mem fun _ _ => K.mul_mem (K.pow_mem (K.pow_mem hω _) _)
    (K.sum_mem fun _ _ => K.div_mem (hu _) (hu _))

theorem attach (hω : IsPrimitiveRoot ω 26) (hk : ω ∈ K)
    (hu : ∀ j, u j ∈ K) (h0 : u 0 = 1) (hf : fixedOrder u C)
    (hv : v ∈ torsionMates u) (hz : profile ω u 0 = 1)
    (hh : profile ω u 13 = 27) : atRow K ω u v C := by
  have ht := CongruenceTorus.Indexed.fixed_torsion hf
  have h1 : profile ω u (↑(13 : ℕ) : Time) = (↑(26 : ℕ) : ℂ) + 1 := by
    norm_num
    exact hh
  have hm := CongruenceTorus.Indexed.Anchor.fixed_midpoint
    (by decide : Nat.Prime 13) (by decide) rfl hω hk hf (member hk hu) hz h1
  have hmate : CongruenceTorus.Indexed.mating u v := hv.1.2.2.2
  have he := (CongruenceTorus.Indexed.opposite_profile hω hv.2 ht hmate).symm
  refine ⟨h0, hf, hv, hz, hh, he, hm.1, hm.2.1, ?_⟩
  rw [mates_eq ht]
  exact hm.2.2.2

theorem roots_mem (ξ ω : ℂ) : ξ ∈ colors ξ ω ∧ ω ∈ colors ξ ω :=
  ⟨Subfield.subset_closure (by simp), Subfield.subset_closure (by simp)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.T39Graph
