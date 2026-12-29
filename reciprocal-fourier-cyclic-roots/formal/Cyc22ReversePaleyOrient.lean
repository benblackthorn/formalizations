module

public import Cyc22ReversePaleyRecover

/-! Both original row orientations, with reflection acting on normalized residues only. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

/-- The row layers admit an affine normalization to the Paley configuration. -/
@[expose] def paleyRows (U : Shore) : Prop :=
  ∃ (s t : Fin 2) (a b : F), s ≠ t ∧ b ≠ 0 ∧
    Layout (pulled a b (keys U s)) (pulled a b (keys U t)) ∧
    pulled a b (keys U t) = short

/-- Image of a residue set under negation. -/
abbrev reflSet (T : Keys) : Keys := T.image (fun x => -x)

theorem refl_mem (x : F) (T : Keys) : x ∈ reflSet T ↔ -x ∈ T := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    simpa using hy
  intro h
  exact Finset.mem_image.mpr ⟨-x,h,neg_neg x⟩

theorem refl_card (T : Keys) : (reflSet T).card = T.card :=
  Finset.card_image_of_injective _ (fun _ _ h => neg_inj.mp h)

theorem reflected_layout {M N : Keys} (h : Layout M N) :
    Layout (reflSet M) (reflSet N) := by
  refine ⟨(refl_card _).trans h.large,(refl_card _).trans h.small,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp h.apart ((refl_mem _ _).mp hx) ((refl_mem _ _).mp hy)
  intro x
  rw [Finset.mem_union,refl_mem,refl_mem,← Finset.mem_union,h.cover]
  have h1 : -x = 1 ↔ x = -1 := neg_eq_iff_eq_neg
  have h2 : -x = -1 ↔ x = 1 := neg_inj
  simp only [ne_eq,h1,h2,and_comm]

theorem refl_pull (a b : F) (M : Keys) :
    pulled a (-b) M = reflSet (pulled a b M) := by
  ext e
  rw [refl_mem]
  simp [pulled,neg_mul,mul_neg]

theorem refl_short : reflSet ({5,-5,2,4} : Keys) = short := by
  ext e
  simp only [reflSet,Finset.image_insert,Finset.image_singleton,neg_neg,short,
    Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem same_slots {U : Shore} {s t i j : Fin 2} {a b c d : F}
    (hr : s ≠ t) (hi : i ≠ j) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : Layout (pulled a b (keys U s)) (pulled a b (keys U t)))
    (g : Layout (pulled c d (keys U i)) (pulled c d (keys U j))) :
    s = i ∧ t = j := by
  have hx := h.large
  have hy := g.small
  rw [pulled_card _ _ hb] at hx
  rw [pulled_card _ _ hd] at hy
  have hn : s ≠ j := by
    intro he
    rw [he,hy] at hx
    omega
  constructor <;> omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
