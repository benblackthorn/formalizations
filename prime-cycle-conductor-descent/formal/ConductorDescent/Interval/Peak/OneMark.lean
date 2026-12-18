module

public import ConductorDescent.Interval.Peak.FourBlocks
public import ConductorDescent.Interval.Peak.Sizes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A marked transition cannot occur with just one full transition
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Uneven

open Full

variable {X Y : Column G}

private theorem inside {a x : ℝ} (hx : 0 < x) (lo : 0 ≤ a) (hi : a ≤ x) :
    |2/x * a - 1| ≤ 1 := by
  rw [abs_le]
  constructor <;> field_simp <;> linarith

private theorem corners (hp : 0 < p) (z : ℕ) (h : z = 0 ∨ z = p) :
    ((1:ℝ) - 2/p * z)^2 = 1 := by
  have : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rcases h with rfl | rfl <;> norm_num [this]

theorem Data.setup (hp : 0 < p) (n : Fintype.card G = 4*p-1)
    (d : Data p X Y) : Full.Setup (kern X Y p) := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have pos : 0 < (p:ℝ) := by linarith
  refine ⟨positive X Y hp,rows X Y,?_,?_,?_⟩
  · intro i
    cases i
    · rw [d.right hp n,Column.diag,d.one,d.two]
      push_cast
      field_simp
      ring
    rw [d.left hp n,Column.diag,ite_eq_left rfl,d.other,Nat.cast_add]
    rw [show (X.a.card:ℝ) = (p:ℝ)-1 from eq_sub_of_add_eq (by exact_mod_cast d.short)]
    field_simp
    ring
  · intro i t ht
    obtain ⟨l,r⟩ := d.bounds hp n ht
    cases i
    · rw [d.right hp n]
      apply inside pos (by positivity)
      exact_mod_cast r
    rw [d.left hp n,ite_eq_right ht]
    have a : 0 ≤ ((p:ℝ)-1)/(2*p-1) := div_nonneg (by linarith) (by linarith)
    have b : ((p:ℝ)-1)/(2*p-1) ≤ 1 :=
      (div_le_iff₀ (by linarith : 0 < 2*(p:ℝ)-1)).mpr (by linarith)
    refine inside pos (add_nonneg (by positivity) a) ?_
    exact (add_le_add le_rfl b).trans (by exact_mod_cast l)
  intro i j h t
  cases i <;> cases j
  · contradiction
  · rw [(d.cross hp n t).2,← Column.inv]
    exact corners hp _ (d.binary _)
  · rw [(d.cross hp n t).1]
    exact corners hp _ (d.binary _)
  contradiction

theorem impossible (hp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (d : Data p X Y) : False := by
  have h := d.setup hp.pos n
  have lb : 43 ≤ Fintype.card G := by omega
  have odd : Odd (Fintype.card G) := Nat.odd_iff.mpr (by omega)
  have : IsCyclic G := Full.cyclic hp lo n (h.card_le lb odd)
  let : CommGroup G := IsCyclic.commGroup
  exact Harmonic.impossible h lb odd

end Uneven

/-- Pooled counts at one marked transition and one transition between full
blocks cannot be divisible by p at every lag. -/
theorem one_short (hp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (e : Edge p G) {A B : Finset G} (a : A.card = p) (b : B.card = p)
    (dv : ∀ t, p ∣ cuts e.left e.right t + cuts A B t) : False := by
  rcases e.sizes with ⟨l,r⟩ | ⟨r,l⟩
  · apply Uneven.impossible hp lo n (X := ⟨e.right,B⟩) (Y := ⟨e.left,A⟩)
    refine ⟨r,b,l,a,fun t => ?_⟩
    simpa only [cuts_inv,Uneven.Column.entry] using dv t⁻¹
  exact Uneven.impossible hp lo n (X := ⟨e.left,A⟩) (Y := ⟨e.right,B⟩) ⟨l,a,r,b,dv⟩

end ConductorDescent.Interval.Peak
