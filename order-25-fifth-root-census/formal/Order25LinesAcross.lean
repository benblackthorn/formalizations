module

public import Order25LinesLaps
public import Order25LinesFixedSplit
import Mathlib.Algebra.Field.ZMod

/-! Restrict the row permutations that can stabilize a chart across translated fibres. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open Order25.RowIncidence.Geometry (Labels normal_line line_iff)

/-- Source and target direction charts need not be equal. -/
@[expose]
def Across (u v r : Equiv.Perm F) : Prop :=
  ∃ a b : F, a ≠ 0 ∧ ∀ s, v (r s) = a * u s + b

/-- The row permutation is conjugate to an affine permutation of the field. -/
@[expose]
def AffineRow (r : Equiv.Perm F) : Prop := ∃ p, Across p p r

theorem Across.next {u v w r t : Equiv.Perm F} (h : Across u v r)
    (k : Across v w t) : Across u w (r.trans t) := by
  obtain ⟨a,b,ha,h⟩ := h
  obtain ⟨c,d,hc,k⟩ := k
  refine ⟨c*a,c*b+d,mul_ne_zero hc ha,?_⟩
  intro s
  change w (t (r s)) = _
  rw [k,h]
  ring

theorem AffineRow.fifth {r : Equiv.Perm F}
    (h : AffineRow r) : AffineRow (Orbit.fifth r) := by
  obtain ⟨p,h⟩ := h
  exact ⟨p,(((h.next h).next h).next h).next h⟩

theorem stable_step (g : Gamma) (L : Labels) (hs : Stable g L) (k : F) :
    Across (L k).val (L (clock g k)).val g.1 := by
  have h := ((stable_iff g L).mp hs k).trans (normal_line (L k)).symm
  obtain ⟨a,ha⟩ := ((line_iff _ _).mp h).exists
  refine ⟨a.1.val,a.2,a.1.property,?_⟩
  intro s
  exact (congrArg (fun p : Equiv.Perm F => p s) ha).symm

theorem stable_affine (g : Gamma) (L : Labels) (hs : Stable g L) :
    AffineRow g.1 := by
  have edge := stable_step g L hs
  by_cases h : g.2.1.val = 1
  · have back : clock g (clock g (clock g (clock g (clock g 0)))) = 0 := by
      simp only [clock,h,one_mul,zero_add]
      exact (by decide : ∀ e : F, e+e+e+e+e=0) _
    have lap := ((((edge 0).next (edge (clock g 0))).next
      (edge (clock g (clock g 0)))).next
      (edge (clock g (clock g (clock g 0))))).next
      (edge (clock g (clock g (clock g (clock g 0)))))
    rw [back] at lap
    have ha : AffineRow (fifth g.1) := ⟨(L 0).val,lap⟩
    rcases fifth_reset g.1 with ⟨j,hj⟩ | he
    · refine ⟨j.symm,1,1,one_ne_zero,?_⟩
      intro s
      obtain ⟨x,rfl⟩ := j.surjective s
      rw [hj,j.symm_apply_apply,j.symm_apply_apply,one_mul]
    · have hk := ha.fifth
      rw [he] at hk
      exact hk
  · obtain ⟨k,hk⟩ := (by decide :
      ∀ q e : F, q ≠ 1 → ∃ k : F, q*k+e = k) _ g.2.2 h
    change clock g k = k at hk
    have t := edge k
    rw [hk] at t
    exact ⟨(L k).val,t⟩

theorem impossible_row (g : Gamma) (h : ¬ AffineRow g.1) :
    FourByFour.fixed act g = 0 := by
  rw [fixed_sum]
  apply Finset.sum_eq_zero
  exact fun L _ => ite_eq_right (fun hs => h (stable_affine g L hs))

end LegendrePairs.Order25.Lines.Orbit
