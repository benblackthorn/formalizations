module

public import Order25LinesSilent
import Order25LinesEquivariant
import Mathlib.Algebra.Field.ZMod

/-! Compute the correction term contributed by additional gauge data. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Tame

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open Order25.RowIncidence.Geometry (Labels Data shear read)

namespace Spin

theorem extra_data (c : Spin) (L : Labels) (hs : Stable c.actor L)
    (he : c.Extra L) (b : F) :
    c.gears L (lineData L b) = lineData L b ∧ shear (read L) (lineData L b) = 0 := by
  have hn : c.key 1 ≠ 0 := mul_ne_zero c.q.property one_ne_zero
  have hg (k : F) (h : k ≠ 0) : c.q.val * c.gain L k = 1 := by
    unfold gain
    rw [he.1 _ (show c.key k ≠ 0 from mul_ne_zero c.q.property h)]
    exact he.2
  constructor
  · refine Prod.ext (Prod.ext ?_ ?_) ?_
    · apply Subtype.ext; funext s; rfl
    · apply Subtype.ext
      funext s
      change c.q.val * (b * (L 1).val (c.r s)) = b * (L 1).val s
      have h := c.edge L hs 1 s
      rw [he.1 _ hn] at h
      rw [h]
      calc
        _ = (c.q.val * c.gain L 1) * (b * (L 1).val s) := by ring
        _ = _ := by rw [hg 1 one_ne_zero,one_mul]
    · funext k
      change c.gain L k * (c.q.val*k*b) = k*b
      by_cases hk : k = 0
      · rw [hk]; ring
      calc
        _ = (c.q.val * c.gain L k) * (k*b) := by ring
        _ = _ := by rw [hg k hk,one_mul]
  · funext k
    apply Subtype.ext
    funext s
    change (shear (read L) (lineData L b) k).val s = 0
    rw [shear_at]
    change (0 : F) + k*(b*(L 1).val s) - k*b*(L k).val s = 0
    by_cases hk : k = 0
    · rw [hk]; ring
    rw [he.1 k hk]
    ring

theorem correction (c : Spin) (L : Labels) (hs : Stable c.actor L) :
    Nat.card (c.Null L) = if c.Extra L then 5 else 1 := by
  by_cases he : c.Extra L
  · rw [ite_eq_left he]
    let t : F → c.Null L := fun b => ⟨lineData L b,c.extra_data L hs he b⟩
    have bij : Function.Bijective t := by
      constructor
      · intro a b h
        have v := congrArg (fun x : c.Null L => x.val.2 1) h
        change 1*a = 1*b at v
        simpa only [one_mul] using v
      · intro a
        exact ⟨a.val.1.2.val 1,Subtype.ext (c.silent_factor L a).symm⟩
    exact (Nat.card_congr (Equiv.ofBijective _ bij)).symm.trans
      (Nat.card_eq_fintype_card.trans (ZMod.card 5))
  · rw [ite_eq_right he]
    let t : Unit → c.Null L := fun _ => ⟨0,map_zero _,map_zero _⟩
    have bij : Function.Bijective t := by
      constructor
      · intro a b _
        exact Subsingleton.elim a b
      · intro a
        have hh : a.val.1.2.val 1 = 0 := by
          by_contra h
          exact he (c.nonzero_extra L a h)
        refine ⟨(),Subtype.ext ?_⟩
        change (0 : Data) = a.val
        have h := c.silent_factor L a
        rw [hh] at h
        rw [h]
        simp [lineData]
        rfl
    exact (Nat.card_congr (Equiv.ofBijective _ bij)).symm.trans
      (Nat.card_eq_fintype_card.trans (by decide : Fintype.card Unit = 1))

end Spin

end LegendrePairs.Order25.Lines.Orbit.Tame
