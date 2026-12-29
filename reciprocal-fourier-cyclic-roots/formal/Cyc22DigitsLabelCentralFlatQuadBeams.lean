module

public import Cyc22DigitsLabelCentralFlatQuadPlane
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

/-- Residues whose slit vector is flat. -/
abbrev origin (y : Quartet) : Keys :=
  Finset.univ.filter fun x => flat3 (slit y x)

/-- Cardinality bound on the radial set for a nonflat slit. -/
abbrev beamTest (i : Fin 4) (u : F) :=
  ¬ flat3 (slit (cloud i) u) → (radial (cloud i) u).card < 4

/-- Small sheet or listed quartet for an ordered pair with nonflat axle. -/
abbrev spanTest (i : Fin 4) (u v : F) :=
  u.val < v.val → ¬ flat3 (axle (slit (cloud i) u) (slit (cloud i) v)) →
    (sheet (cloud i) u v).card < 4 ∨
      ∃ k, sheet (cloud i) u v = positions (pocket i k)

theorem axis_swap (x y : Vec ℤ) (h : ¬ flat3 (axle x y)) : ¬ flat3 (axle y x) := by
  intro he
  have hh : axle y x = -axle x y := by
    funext i
    fin_cases i <;> simp [axle] <;> ring
  apply h
  rw [← embed_flat,← neg_eq_zero]
  have hf : embed3 (axle y x) = -embed3 (axle x y) := by
    rw [hh]
    funext i
    simp [embed3]
  rw [← hf,embed_flat]
  exact he

theorem distinct_axis {u v : F} (h : ¬ flat3 (axle (slit y u) (slit y v))) : u ≠ v := by
  rintro rfl
  apply h
  simp [flat3,axle,mul_comm]

theorem escape4 (ht : T.card = 4) (he : D.card < 4) : ∃ u ∈ T, u ∉ D := by
  by_contra hh
  have ha : T ⊆ D := fun u hu => not_not.mp fun hd => hh ⟨u,hu,hd⟩
  have := Finset.card_le_card ha
  omega

theorem two_rays (i : Fin 4) (ht : T.card = 4) (ho : (origin (cloud i)).card < 4)
    (hb : ∀ u, beamTest i u) :
    ∃ u ∈ T, ∃ v ∈ T, u.val < v.val ∧
      ¬ flat3 (axle (slit (cloud i) u) (slit (cloud i) v)) := by
  obtain ⟨u,hu,he⟩ := escape4 ht ho
  have h₀ : ¬ flat3 (slit (cloud i) u) := fun hp =>
    he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
  obtain ⟨v,hv,hr⟩ := escape4 ht (hb u h₀)
  have hx := mt radial_mem.mpr hr
  have hn : u.val ≠ v.val := fun e => distinct_axis hx (by
    rw [← ZMod.natCast_zmod_val u,e,ZMod.natCast_zmod_val])
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact ⟨u,hu,v,hv,hl,hx⟩
  exact ⟨v,hv,u,hu,hl,axis_swap _ _ hx⟩

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
