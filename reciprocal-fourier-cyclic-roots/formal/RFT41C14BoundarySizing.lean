module

public import RFT41C14BoundaryMask

public section

/- Both shores are genuinely mixed, neither has a full bit, and
   collisions cost a key independently of how the bits are ordered. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

theorem keys_count (U : Mask) : (keys U).card + (Both U).card = U.card := by
  have count (L : Layer) : L.card = ∑ t : K, if t ∈ L then (1:ℕ) else 0 := by
    have e : Finset.univ.filter (fun t => t ∈ L) = L := by ext; simp
    rw [← Finset.sum_filter,e]
    simp
  rw [card_layers U,count,count,count,count,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases f : t ∈ layer U false <;> by_cases g : t ∈ layer U true <;>
    simp [keys,Both,f,g]

theorem key_bound (U : Mask) : (keys U).card ≤ 7 := by
  have z := Finset.card_le_univ (keys U)
  rwa [ZMod.card] at z

variable {U V : Mask} {d x : Axis}

theorem Frame.no_full (h : Frame q U V d x) (hq : IsPrimitiveRoot q 14)
    (a : Bool) : (layer U a).card < 7 :=
  lt_of_lt_of_le (h.short hq a) (key_bound V)

theorem Frame.mixed (h : Frame q U V d x) (hq : IsPrimitiveRoot q 14)
    (a : Bool) : part d a ≠ 0 := by
  intro dead
  apply h.unpaired hq
  ext t
  rw [h.flip.toLive.combo_at hq,h.flip.toLive.combo_at hq]
  cases a
  · simp [combine,dead,image,Finset.sum_neg_distrib]
  · simp [combine,dead]

theorem Frame.bound (h : Frame q U V d x) (hq : IsPrimitiveRoot q 14)
    (a : Bool) : (Both V).card < (layer U a).card :=
  h.toLive.separate hq a (h.mixed hq a)

theorem Frame.low (h : Frame q U V d x) (hq : IsPrimitiveRoot q 14) :
    6 ≤ U.card := by
  have a := h.flip.short hq false
  have b := h.flip.short hq true
  have z := keys_count U
  have y := card_layers V
  have t := h.total
  omega

theorem Frame.shape6 (h : Frame q U V d x) (hq : IsPrimitiveRoot q 14)
    (six : U.card = 6) (a : Bool) :
    2 ≤ (layer U a).card ∧ (layer U a).card ≤ 4 ∧
    3 ≤ (layer V a).card ∧ (layer V a).card ≤ 5 := by
  have countU := keys_count U
  have countV := keys_count V
  have m := card_layers U
  have n := card_layers V
  have lim := key_bound V
  have p := h.total
  have b := h.bound hq false
  have c := h.bound hq true
  have y := h.flip.short hq false
  have z := h.flip.short hq true
  cases a <;> omega

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
