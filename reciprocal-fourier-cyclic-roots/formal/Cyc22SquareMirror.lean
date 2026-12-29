module

public import Cyc22SquareLines
import Mathlib.Data.Nat.Choose.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- What is forced by the two-sided lower envelope and the compulsory
D,E mates. The two free slots are not counted here. -/
@[expose] def mirrorBase (f : ℕ × ℕ → ℤ) : ℤ :=
  8712000 * f (0,0) + 2323200 * (f (1,0) + f (0,1)) +
    2265120 * (f (2,1) + f (1,2))

/-- Explicit remaining finite input. The two free bins are unrestricted
apart from their physical size; in particular no alphabet of unobserved
types is assumed. The equation tests the actual line statistic. -/
structure CentralMirror (q : C22ProjectiveRoot) : Prop where
  cap : CentralCap q
  lower : ∃ u v : ℕ × ℕ, u.1 ≤ 11 ∧ u.2 ≤ 11 ∧ v.1 ≤ 11 ∧ v.2 ≤ 11 ∧
    ∀ f : ℕ × ℕ → ℤ, lineSum q f = mirrorBase f + 48400 * (f u + f v)

/-- The two directional single-shore denominators coincide. -/
theorem axis_dvd {q : C22ProjectiveRoot} (h : CentralCap q) {i : ℕ}
    (hi : i ≤ 11) :
    ((11+i).choose i : ℤ) ∣ lineSum q (lineTest i 0) ∧
    ((11+i).choose i : ℤ) ∣ lineSum q (lineTest 0 i) := by
  have hx := central_dvd (q := q) (m := 11-i) (n := 11) h (by omega) le_rfl
  have hy := central_dvd (q := q) (m := 11) (n := 11+i) h le_rfl (by omega)
  have e₁ : 11-(11-i) = i := by omega
  have e₂ : 22-(11-i) = 11+i := by omega
  have e₃ : 11+i-11 = i := by omega
  have e₄ : 22-11 = 11 := rfl
  simp only [multiplicity, e₁, e₂, e₃, e₄, Nat.sub_self, Nat.choose_zero_right,
    Nat.mul_one, Nat.one_mul] at hx hy
  exact ⟨hx,hy⟩

private theorem axis_base {i : ℕ} (hp : 0 < i) :
    ((11+i).choose i : ℤ) ∣ mirrorBase (lineTest i 0) ∧
    ((11+i).choose i : ℤ) ∣ mirrorBase (lineTest 0 i) := by
  by_cases h₁ : i = 1
  · subst i
    decide
  by_cases h₂ : i = 2
  · subst i
    decide
  have hz : ∀ n ≤ 2, Nat.choose n i = 0 :=
    fun _ _ => Nat.choose_eq_zero_of_lt (by omega)
  simp only [mirrorBase, lineTest, hz 0 (by decide), hz 1 (by decide), hz 2 le_rfl,
    Nat.zero_mul, Nat.cast_zero, mul_zero, add_zero, dvd_zero, and_self]

/-- Maximal-coordinate elimination uses only these eleven small scalar
denominators. No binomial coefficient is evaluated by a large Pascal tree. -/
theorem axis_separates {i : ℕ} (hp : 0 < i) (hi : i ≤ 11) :
    ¬ ((11+i).choose i : ℤ) ∣ 48400 ∧ ¬ ((11+i).choose i : ℤ) ∣ 96800 := by
  rw [Nat.choose_eq_fast_choose]
  have hr : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨
    i=11 := by omega
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem axis_ordered {x y : ℕ} (hx : x ≤ 11) (hy : y ≤ x)
    (h : ∀ i : ℕ, 0 < i → i ≤ 11 →
      ((11+i).choose i : ℤ) ∣ 48400 * ((x.choose i : ℤ) + (y.choose i : ℤ))) :
    x = 0 := by
  by_contra hn
  have hp : 0 < x := by omega
  have hv := h x hp hx
  obtain ⟨h₁,h₂⟩ := axis_separates hp hx
  rcases Nat.eq_or_lt_of_le hy with he|hl
  · rw [he, Nat.choose_self, Nat.cast_one] at hv
    rw [show (48400 : ℤ) * (1+1) = 96800 by decide] at hv
    exact h₂ hv
  · rw [Nat.choose_self, Nat.choose_eq_zero_of_lt hl, Nat.cast_one, Nat.cast_zero,
      add_zero, mul_one] at hv
    exact h₁ hv

theorem axis_empty {x y : ℕ} (hx : x ≤ 11) (hy : y ≤ 11)
    (h : ∀ i : ℕ, 0 < i → i ≤ 11 →
      ((11+i).choose i : ℤ) ∣ 48400 * ((x.choose i : ℤ) + (y.choose i : ℤ))) :
    x = 0 ∧ y = 0 := by
  rcases le_total y x with hle|hle
  · have hz := axis_ordered hx hle h
    omega
  · have hz := axis_ordered hy hle (fun i hp hi => by
      rw [add_comm (y.choose i : ℤ)]
      exact h i hp hi)
    omega

/-- Both coordinates of both surplus half-positions are forced to vanish.
This proves the entire marginal, not a particular pairing of the labels. -/
theorem mirror_exact {q : C22ProjectiveRoot} (h : CentralMirror q)
    (f : ℕ × ℕ → ℤ) :
    lineSum q f = mirrorBase f + 96800 * f (0,0) := by
  obtain ⟨u,v,hu,hv,hw,hz,hr⟩ := h.lower
  have hx := axis_empty hu hw (fun i hp hi => by
    have hd := (axis_dvd h.cap hi).1
    rw [hr] at hd
    have hs := dvd_sub hd (axis_base hp).1
    rw [add_sub_cancel_left] at hs
    simpa only [lineTest, Nat.choose_zero_right, Nat.mul_one] using hs)
  have hy := axis_empty hv hz (fun i hp hi => by
    have hd := (axis_dvd h.cap hi).2
    rw [hr] at hd
    have hs := dvd_sub hd (axis_base hp).2
    rw [add_sub_cancel_left] at hs
    simpa only [lineTest, Nat.choose_zero_right, Nat.one_mul] using hs)
  have ue : u = (0,0) := Prod.ext hx.1 hy.1
  have ve : v = (0,0) := Prod.ext hx.2 hy.2
  rw [hr,ue,ve]
  omega

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
