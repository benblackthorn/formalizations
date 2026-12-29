module

public import Cyc22PlanePairMoment

/-! A triple of keys yields an integer point cloud, retaining every duplicate label. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Distinct positions of the three short-band coordinates. -/
abbrev Separated (a b c : F) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- Three ordered coordinates of an integer sign or border point. -/
structure Point where
  /-- First integer coordinate of the plane point. -/
  first : ℤ
  /-- Second integer coordinate of the plane point. -/
  second : ℤ
  /-- Third integer coordinate of the plane point. -/
  third : ℤ

instance : DecidableEq Point := by
  intro x y
  exact decidable_of_iff
    (x.first = y.first ∧ x.second = y.second ∧ x.third = y.third)
    (by cases x; cases y; exact (Iff.of_eq (Point.mk.injEq ..)).symm)

/-- Ordered sign readings; the index x is not identified by the reading. -/
@[expose] def viewAt (a b c x : F) : Point :=
  ⟨tone (x - a), tone (x - b), tone (x - c)⟩

/-- A labelled affine relation over the actual scalar field. -/
abbrev InPlane {ι : Type} (v : ι → Point) (S : Finset ι) : Prop :=
  ∃ r s t u : ℂ, ¬ (r = 0 ∧ s = 0 ∧ t = 0) ∧
    ∀ x ∈ S, u + (r * (v x).first + (s * (v x).second + t * (v x).third)) = 0

theorem triple_read {a b c : F} (h : Separated a b c) {B : Signal}
    (w : Within {a, b, c} B) (x : F) :
    charge B x = B a * (viewAt a b c x).first +
      (B b * (viewAt a b c x).second + B c * (viewAt a b c x).third) := by
  have ha : a ∉ ({b, c} : Keys) := by simp [h.1, h.2.1]
  have hb : b ∉ ({c} : Keys) := by simp [h.2.2]
  simp only [charge_support w, Finset.sum_insert ha, Finset.sum_insert hb,
    Finset.sum_singleton, viewAt, signWave]

theorem read_nonzero {a b c : F} {B : Signal} (w : Within {a, b, c} B) (hn : B ≠ 0) :
    ¬ (B a = 0 ∧ B b = 0 ∧ B c = 0) := by
  intro z
  apply hn
  funext x
  by_contra hx
  have r := w x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at r
  rcases r with rfl | rfl | rfl
  · exact hx z.1
  · exact hx z.2.1
  · exact hx z.2.2

theorem triple_lift {a b c : F} (h : Separated a b c) (r s t : ℂ) :
    ∃ B : Signal, Within {a, b, c} B ∧ B a = r ∧ B b = s ∧ B c = t := by
  let B : Signal := fun x => if x = a then r else if x = b then s else if x = c then t else 0
  refine ⟨B, ?_, by simp [B], by simp [B, h.1.symm], by simp [B, h.2.1.symm, h.2.2.symm]⟩
  intro x hx
  by_contra ha
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  exact hx (by simp [B, ha.1, ha.2.1, ha.2.2])

theorem triple_iff {a b c : F} (h : Separated a b c) (S : Keys) :
    Coplanar {a, b, c} S ↔ InPlane (viewAt a b c) S := by
  constructor
  · rintro ⟨u, B, w, n, e⟩
    exact ⟨B a, B b, B c, u, read_nonzero w n, fun x hx => by
      rw [← triple_read h w]; exact e x hx⟩
  · rintro ⟨r, s, t, u, n, e⟩
    obtain ⟨B, w, ha, hb, hc⟩ := triple_lift h r s t
    refine ⟨u, B, w, ?_, ?_⟩
    · intro z
      exact n ⟨ha.symm.trans (congrFun z a), hb.symm.trans (congrFun z b),
        hc.symm.trans (congrFun z c)⟩
    · intro x hx
      rw [triple_read h w, ha, hb, hc]
      exact e x hx

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
