module

public import Order25LinesEntries
public import Order25OrbitAffinePositive
import Order25LinesCocycle
import Order25OrbitGramActor

/-! Pass between complex unit rephasings and exponent tables for a row translation. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Compare

open LegendrePairs.QuinticTranslation.LabelGuard (Move Reads Table Site)
open LegendrePairs.QuinticTranslation.LabelGuard.TransposeJoin (T)
open LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer (HasTranslation actor_iff_of_gram)
open LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized (HasColumn)
open LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale

open scoped Classical ComplexConjugate

theorem same_transpose (A : Table) : table (T A) = fun i j => table A j i := rfl

theorem same_column (A : Table) : HasColumn A ↔ HasTranslation (T A) := Iff.rfl

/-- Lift arbitrary complex phase factors by taking their actual products
    on the original slots. No individual factor is assumed to be a fifth root. -/
theorem ordinary_table (A B : Table) :
    PhysicalOrd (table A) (table B) ↔ Affine.tag A = Affine.tag B := by
  rw [Affine.tag_eq]
  constructor
  · rintro ⟨R,S,a,b,_,_,h⟩
    obtain ⟨f,g,he⟩ := gain_split (X := fun i j => A (R i) (S j)) (Y := B)
      (a := a) (b := b) h
    exact ⟨⟨R,S,f,g⟩,he⟩
  · rintro ⟨m,h⟩
    refine ⟨m.rows,m.cols,(fun i => tone (m.f i)),(fun j => tone (m.g j)),
      (fun i => tone_unit _),(fun j => tone_unit _),?_⟩
    intro i j
    simp only [table,h i j,tone_add]

theorem raw_actor {A : Table} (h : Gram (table A)) :
    HasTranslation A ↔
      ∃ m : Move, Reads m A A ∧ m.cols = Equiv.refl Site ∧ m.rows (0,0) ≠ (0,0) := by
  refine actor_iff_of_gram A (0,0) tone (starRingEnd ℂ) Affine.Positive.phase_zero
    tone_add conj_tone ?_
  intro i k hik
  exact (h i k).trans (ite_eq_right hik)

theorem arm_table (A : Table) (gram : Gram (table A)) :
    RowArm (table A) ↔ HasTranslation A := by
  rw [raw_actor gram]
  constructor
  · intro arm
    obtain ⟨p,w,_,⟨j,hj⟩,hp⟩ := normal_step arm
    let f : Axis → F := fun i => A i (0,0) - A (p i) (0,0)
    refine ⟨⟨p,Equiv.refl _,f,(fun k => -w k)⟩,?_,rfl,?_⟩
    · intro i k
      change A i k = A (p i) k + f i + -w k
      have t : A (p i) k = normal A i k + w k + A (p i) (0,0) := by
        rw [← hp]
        unfold normal
        ring
      rw [t]
      unfold normal f
      ring
    · change p (0,0) ≠ (0,0)
      intro he
      have t := hp (0,0) j
      rw [he] at t
      exact hj (add_left_cancel (t.symm.trans (add_zero _).symm))
  · rintro ⟨m,h,cols,moved⟩
    have e (i j : Axis) : A (m.rows i) j = A i j + -m.f i + -m.g j := by
      have t := h i j
      rw [cols] at t
      change A i j = A (m.rows i) j + m.f i + m.g j at t
      rw [t]
      ring
    refine ⟨m.rows,(fun i => tone (-m.f i)),(fun j => tone (-m.g j)),
      (fun _ => tone_unit _),(fun _ => tone_unit _),?_,?_⟩
    · by_contra same
      apply moved
      apply row_distinct (normal_bands ((gram_bands A).mp gram))
      intro j
      have hg : m.g j = m.g (0,0) := by
        by_contra hn
        apply same
        refine ⟨j,(0,0),?_⟩
        intro z
        have t := congrArg (fun x : F => -x) (tone_inj z)
        exact hn (by simpa only [neg_neg] using t)
      unfold normal
      rw [e,e,hg]
      ring
    · intro i j
      unfold table
      rw [e,tone_add,tone_add]

end LegendrePairs.Order25.Lines.Orbit.Compare
