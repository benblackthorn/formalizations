module

public import BHP3GaussRestriction


public section

/- The literal centering is the two successive actions of I - J₁₀/10.
Each index is a bit followed by an offset, with no change of origin. -/
namespace BHP3Rect.Gauss

/-- The two blocks of five rows or columns in the order-ten seed. -/
abbrev Axis := Bool × F
/-- Arrays on all physical row and column pairs over the chosen coefficient type. -/
abbrev Tape (K : Type*) := Site → K

variable {K : Type*} [CommRing K]

/-- The row and column sums of the array vanish separately. -/
@[expose] def W (f : Tape K) : Prop :=
  (∀ i : Axis, (∑ j : Axis, f (i,j)) = 0) ∧
  (∀ j : Axis, (∑ i : Axis, f (i,j)) = 0)

/-- Translate each of the two five-element blocks by its own residue. -/
@[expose] def slide (k : Bool → F) : Axis ≃ Axis where
  toFun i := (i.1, i.2 + k i.1)
  invFun i := (i.1, i.2 - k i.1)
  left_inv i := by
    change (i.1, i.2 + k i.1 - k i.1) = i
    rw [add_sub_cancel_right]
  right_inv i := by
    change (i.1, i.2 - k i.1 + k i.1) = i
    rw [sub_add_cancel]

private theorem vanish [IsDomain K] {a b : K} (ha : a ≠ 1) (h : b = a * b) :
    b = 0 := by
  have e : (a - 1) * b = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ha)

variable [IsDomain K] {χ : Phase K} {ν : Plane} {f : Tape K}

private theorem fixed_row (hn : χ.val 1 ≠ 1) (hf : Active χ ν f)
    (p : Bool) (s : F) (x : Plane) (hr : r p x = 0) (hp : pairing ν x = 1) :
    (∑ j : Axis, f ((p,s),j)) = 0 := by
  apply vanish hn
  let e := slide (fun q => c q x)
  calc
    _ = ∑ j : Axis, χ.val 1 * f ((p,s),e j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (hf ((p,s),j) x).trans (by simp [hp, move, hr, e, slide])
    _ = _ := by rw [← Finset.mul_sum, Equiv.sum_comp e (fun j => f ((p,s),j))]

private theorem fixed_col (hn : χ.val 1 ≠ 1) (hf : Active χ ν f)
    (q : Bool) (t : F) (x : Plane) (hc : c q x = 0) (hp : pairing ν x = 1) :
    (∑ i : Axis, f (i,(q,t))) = 0 := by
  apply vanish hn
  let e := slide (fun p => r p x)
  calc
    _ = ∑ i : Axis, χ.val 1 * f (e i,(q,t)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (hf (i,(q,t)) x).trans (by simp [hp, move, hc, e, slide])
    _ = _ := by rw [← Finset.mul_sum, Equiv.sum_comp e (fun i => f (i,(q,t)))]

theorem special_W (hn : χ.val 1 ≠ 1) (hf : Active χ (3,1) f) : W f := by
  constructor
  · rintro ⟨p,s⟩
    cases p
    · exact fixed_row hn hf false s (0,1) (by decide) (by decide)
    · exact fixed_row hn hf true s (4,4) (by decide) (by decide)
  · rintro ⟨q,t⟩
    cases q
    · exact fixed_col hn hf false t (2,0) (by decide) (by decide)
    · exact fixed_col hn hf true t (1,-2) (by decide) (by decide)

theorem generic_W (hn : χ.val 1 ≠ 1) (x : Fin 3 → K) : W (genericSite χ x) := by
  have hf := active_expand χ (1,0) (genericIn x)
  constructor
  · rintro ⟨p,s⟩
    cases p
    · have h (t : F) :
          genericSite χ x ((false,s),(true,t)) =
            -genericSite χ x ((false,s),(false,t)) := by
        simp [genericSite, expand, bits, genericIn, pairing, coord, unshift]
      rw [Fintype.sum_prod_type, show (Finset.univ : Finset Bool) =
          {false,true} by decide, Finset.sum_insert (by decide :
          false ∉ ({true} : Finset Bool)), Finset.sum_singleton]
      simp only [h, Finset.sum_neg_distrib, add_neg_cancel]
    · exact fixed_row hn hf true s (1,1) (by decide) (by decide)
  · rintro ⟨q,t⟩
    cases q
    · exact fixed_col hn hf false t (1,0) (by decide) (by decide)
    · exact fixed_col hn hf true t (1,-2) (by decide) (by decide)

end BHP3Rect.Gauss
