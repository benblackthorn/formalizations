module

public import ConductorDescent.Statements.NineteenCirculants
public import ConductorDescent.Interval.NineteenFour
import ConductorDescent.SmallNorm.InverseCounts
import Mathlib.Tactic.Ring

/-!
# The support of a signed circulant
-/

public section

namespace ConductorDescent.Statements

open Order19

namespace Order19

open Finset Interval.Nineteen

variable {Y : Time → ℤ} {a b : Time}

theorem SignedCirculant.data (h : SignedCirculant Y) :
    Interval.Nineteen.Signed Y :=
  ⟨by simp [Time,CyclicTime],h.1,fun t => (h.2.2 t).2,fun t => (h.2.2 t).1,h.2.1⟩

theorem signed_circulant (h : Interval.Nineteen.Signed Y) : SignedCirculant Y :=
  ⟨h.zero,h.sum,fun t => ⟨h.symmetric t,h.values t⟩⟩

open scoped Classical in
private theorem two_sites {G : Type} [Group G] [Fintype G] (j : ℤ) (Y : G → ℤ) (c : G) :
    Interval.heightSet Y j = {c,c⁻¹} ↔ {t | Y t = j} = ({c,c⁻¹} : Set G) := by
  simp only [Finset.ext_iff,Set.ext_iff,mem_insert,mem_singleton,on_side,
    Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]

theorem four_iff : FourEntries Y a b ↔ Four Y a b := by
  constructor
  · rintro ⟨hy,ha,hb⟩
    exact ⟨hy.data,(two_sites _ _ _).mpr ha,(two_sites _ _ _).mpr hb⟩
  intro h
  exact ⟨signed_circulant h.signed,(two_sites _ _ _).mp h.plus,(two_sites _ _ _).mp h.minus⟩

theorem SquareBound.integral (h : SquareBound Y) : Bounded Y := by
  intro v
  have e := h (fun t => v t)
  unfold applyReal at e
  unfold energy action
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  exact e

theorem square_identity (Y : Time → ℤ) : squareRow Y 1 = energy Y := by
  simp only [squareRow,inv_one,one_mul,energy,pow_two]

theorem SignedCirculant.support (h : SignedCirculant Y) :
    squareRow Y 1 = ((univ.filter fun t => Y t ≠ 0).card : ℤ) := by
  rw [square_identity,energy]
  have e (t : Time) : Y t ^ 2 = if Y t ≠ 0 then 1 else 0 := by
    rcases (h.2.2 t).2 with v | v | v <;> norm_num [v]
  simp only [e,sum_boole]

theorem SignedCirculant.four_dvd (h : SignedCirculant Y) : 4 ∣ squareRow Y 1 := by
  have even : 2 ∣ (Interval.heightSet Y 1).card := by
    rw [Interval.heightSet,card_filter]
    apply SmallNorm.even_inverse (by simp [Time,CyclicTime]; decide)
    · simp [h.1]
    intro t
    rw [h.data.symmetric]
  obtain ⟨k,hk⟩ := even
  rw [square_identity,← h.data.half (j := 1) (.inl rfl),hk]
  exact ⟨↑k,by push_cast; ring⟩

end Order19

end ConductorDescent.Statements
