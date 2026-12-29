module

public import Cyc22EraseInterpolation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Prod

public section

/- The defect is the dimension of an ideal of the original
   algebra. It detects hidden components and nilpotent thickness,
   while leaving the open summand entirely unchanged. -/
namespace Cyc22.LengthInterface.Erasure.Scheme
open scoped BigOperators Classical
noncomputable section

variable {S C : Type} [CommRing S] [Algebra ℂ S] [CommRing C] [Algebra ℂ C]
variable {ι : Type} {r : S →ₐ[ℂ] C} {g : S} {p : ι → S →ₐ[ℂ] ℂ}

theorem no_hidden_powers (loc : Principal r g) (closed : ∀ i, p i g = 0)
    (joint : Function.Injective (readAll r p)) (x : S) : r x = 0 ↔ g*x = 0 := by
  constructor
  · intro hx
    apply joint
    rw [map_zero,read_zero]
    exact ⟨by rw [map_mul,hx,mul_zero],fun i => by rw [map_mul,closed i,zero_mul]⟩
  · intro hx
    apply loc.cancel 1
    rw [pow_one,← map_mul,hx,map_zero,mul_zero]

theorem nilpotent_iff (joint : Function.Injective (readAll r p)) (x : S) :
    IsNilpotent x ↔ IsNilpotent (r x) ∧ ∀ i, p i x = 0 := by
  constructor
  · intro hx
    exact ⟨hx.map r,fun i => (hx.map (p i)).eq_zero⟩
  · rintro ⟨⟨n,hn⟩,vanish⟩
    refine ⟨n+1,?_⟩
    apply joint
    rw [map_zero,read_zero]
    refine ⟨?_,?_⟩
    · rw [map_pow,pow_succ,hn,zero_mul]
    · intro i
      rw [map_pow,pow_succ,vanish i,mul_zero]

variable [Module.Finite ℂ S] [Fintype ι]

theorem price_iff (loc : Principal r g) (sep : Function.Injective p)
    (closed : ∀ i, p i g = 0) :
    Module.finrank ℂ C + Fintype.card ι = Module.finrank ℂ S ↔
      Function.Injective (readAll r p) := by
  let : Module.Finite ℂ C := Module.Finite.of_surjective r.toLinearMap loc.onto
  constructor
  · intro price
    have eq : Module.finrank ℂ S = Module.finrank ℂ (C × (ι → ℂ)) := by
      rw [Module.finrank_prod,Module.finrank_pi]
      exact price.symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (readAll r p).toLinearMap) eq).mpr (onto_all loc sep closed)
  · intro joint
    have e := (schemeEquiv loc sep closed joint).toLinearEquiv.finrank_eq
    rw [Module.finrank_prod,Module.finrank_pi] at e
    exact e.symm

theorem reduced_iff (loc : Principal r g) (sep : Function.Injective p)
    (closed : ∀ i, p i g = 0) (joint : Function.Injective (readAll r p)) :
    IsReduced S ↔ IsReduced C := by
  constructor
  · intro h
    let : IsReduced S := h
    refine ⟨fun c hc => ?_⟩
    obtain ⟨x,hx,zero⟩ := fill loc.onto loc.unit sep closed c (fun _ => 0)
    have nil : IsNilpotent x :=
      (nilpotent_iff joint x).mpr ⟨by rw [hx]; exact hc,zero⟩
    exact hx.symm.trans (by rw [nil.eq_zero,map_zero])
  · intro h
    let : IsReduced C := h
    refine ⟨fun x hx => ?_⟩
    apply joint
    rw [map_zero,read_zero]
    exact ⟨(hx.map r).eq_zero,fun i => (hx.map (p i)).eq_zero⟩

end
end Cyc22.LengthInterface.Erasure.Scheme
