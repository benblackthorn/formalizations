module

public import Cyc22BandEightConstantRowsImage
public import Cyc22BandEightConstantGauss
public import Cyc22TwelveInversion

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
namespace ConstantFourier

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  (phase phase_add chi chi_minus up opp orthogonal)

open ConstantRows (rows mem_rows level_iff across_iff)
attribute [local irreducible] rows

/-- Unnormalized inverse transform of the frequency packet. -/
@[expose] def inverse (q : C22ProjectiveRoot) (P : K → ℂ) (x : K) : ℂ :=
  ∑ t : K, P t * phase q (-(x*t))

theorem restored (q : C22ProjectiveRoot) (P : K → ℂ) (y : K) :
    (∑ x : K, inverse q P x * phase q (x*y)) = 11 * P y := by
  calc
    _ = ∑ x : K, ∑ t : K, P t * phase q ((y-t)*x) := by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [inverse,Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro t _
      rw [mul_assoc,← phase_add,show -(x*t)+x*y = (y-t)*x by ring]
    _ = ∑ t : K, P t * ∑ x : K, phase q ((y-t)*x) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = 11 * P y := by
      simp only [orthogonal,sub_eq_zero,mul_ite,mul_zero]
      simp [mul_comm]

theorem line {U : Shore} (hu : U ∈ rows) :
    ∃ (α : Fin 2) (a b : K) (c e : ℂ), a ≠ b ∧ keys U (opp α) = {a,b} ∧
      (e = 0 ∨ e = 1) ∧ ∀ x : K, x ∉ keys U α → c + chi (x-a) + e * chi (x-b) = 0 := by
  obtain ⟨r,hs,hz⟩ := mem_rows.mp hu
  unfold ConstantRows.Allowed at hz
  obtain ⟨a,b,n,p,h⟩ := hz
  rcases h with ⟨s,_,z⟩ | z
  · refine ⟨r.1,a,b,-(up s),0,n,hs.trans p,Or.inl rfl,?_⟩
    intro x hx
    have h : x ∈ (keys U r.1)ᶜ := Finset.mem_compl.mpr hx
    rw [z] at h
    have ch : chi (x-a) = up s := congrArg up (level_iff.mp h)
    simp [ch]
  · refine ⟨r.1,a,b,0,1,n,hs.trans p,Or.inr rfl,?_⟩
    intro x hx
    have h : x ∈ (keys U r.1)ᶜ := Finset.mem_compl.mpr hx
    rw [z] at h
    have pow : (x-a)^5 = (-(x-b))^5 := by rw [across_iff.mp h]; ring
    have ch : chi (x-a) = chi (-(x-b)) := congrArg up pow
    rw [chi_minus] at ch
    simp [ch]

theorem supported (q : C22ProjectiveRoot) {U : Shore} (hu : U ∈ rows) :
    ∃ (α : Fin 2) (a b : K) (c e : ℂ) (A : K → ℂ),
      a ≠ b ∧ keys U (opp α) = {a,b} ∧ (e = 0 ∨ e = 1) ∧
      (∀ x : K, x ∉ keys U α → A x = 0) ∧
      ∀ y : K, (∑ x : K, A x * phase q (x*y)) = 11 * packet q a b c e y := by
  obtain ⟨α,a,b,c,e,n,hp,he,hz⟩ := line hu
  refine ⟨α,a,b,c,e,inverse q (packet q a b c e),n,hp,he,?_,restored q _⟩
  intro x hx
  rw [inverse,inverse_value,hz x hx,mul_zero]

end ConstantFourier
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight

end
