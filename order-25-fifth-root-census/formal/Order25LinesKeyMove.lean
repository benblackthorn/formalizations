module

public import Order25LinesDispatch
public import Order25LinesCyclicCore
import Order25LinesConjugate

/-! Reduce the fibre permutation to centered and unit cases. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open LegendrePairs.Order25.FourByFour (Row grid fixed)

theorem center_key (r : Perm5) (q : Nonzero5) (e : F) (h : q.val ≠ 1) :
    fixed act (r,q,e) = fixed act (r,q,0) := by
  obtain ⟨c,hc⟩ := (by decide : ∀ u v : F, u ≠ 1 → ∃ x : F, u*x+v=x)
    q.val e h
  apply fixed_conj _ _ (Equiv.refl _,⟨1,one_ne_zero⟩,c)
  · exact fun _ => rfl
  · intro k
    change q.val*(1*k+c)+e = 1*(q.val*k+0)+c
    rw [one_mul,one_mul,add_zero,mul_add,add_assoc,hc]

theorem unit_key (r : Perm5) (e : F) (h : e ≠ 0) :
    fixed act (r,⟨1,one_ne_zero⟩,e) = fixed act (r,⟨1,one_ne_zero⟩,1) := by
  apply fixed_conj _ _ (Equiv.refl _,⟨e,h⟩,0)
  · exact fun _ => rfl
  · intro k
    change 1*(e*k+0)+e = e*(1*k+1)+0
    ring

/-- Reductions used inside a representative proof only. Both orientations
    of a primitive fourth slope remain separate inputs to the second test. -/
theorem all_keys (r : Perm5) (i : Row)
    (ht : ∀ e : F, fixed act (r,⟨1,one_ne_zero⟩,e) =
      if e=0 then grid 5 i .id else grid 5 i .translation)
    (hd : ∀ q : Nonzero5, q.val ≠ 1 →
      fixed act (r,q,0) = grid 5 i (if q.val = -1 then .neg else .fourth)) :
    Scores r i := by
  rintro ⟨q,e⟩
  by_cases h : q.val = 1
  · have hq : q = ⟨1,one_ne_zero⟩ := Subtype.ext h
    subst q
    rw [ht]
    by_cases he : e = 0 <;> simp [slotTag,he]
  · rw [center_key r q e h,hd q h]
    simp [slotTag,h]

end LegendrePairs.Order25.Lines.Orbit
