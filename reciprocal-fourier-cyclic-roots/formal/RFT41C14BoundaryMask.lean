module

public import RFT41C14BoundaryMix

public section

/- A paired shore would force every nonempty opposite layer to
   occupy all seven addresses. Neither counting nor discarding a
   multiplicity at a tied pair can replace these two implications. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

/-- Nonempty masks of total size fourteen with the prescribed complementary supports. -/
structure Frame (q : ℂ) (U V : Mask) (d x : Axis) : Prop where
  toLive : Live q U V d x
  hit : U.Nonempty
  other : V.Nonempty
  total : U.card + V.card = 14

variable {U V : Mask} {d x : Axis}

theorem Frame.flip (h : Frame q U V d x) : Frame q V U x d :=
  ⟨h.toLive.flip,h.other,h.hit,(Nat.add_comm _ _).trans h.total⟩

theorem Live.all_if_empty (h : Live q U V d x) (hq : IsPrimitiveRoot q 14)
    (a : Bool) (dead : combine x a = 0) : layer U a = Finset.univ := by
  ext t
  rw [h.combo_at hq,dead,zero_image]
  simp

theorem Live.paired_forces (h : Live q U V d x) (hq : IsPrimitiveRoot q 14)
    (tie : layer V false = layer V true) (b : Bool) :
    (layer U b).card = 0 ∨ (layer U b).card = 7 := by
  by_cases e : (layer U b).card = 0
  · exact Or.inl e
  right
  have nz : part d b ≠ 0 := by
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < (layer U b).card by omega)
    exact fun dead => ((h.part_at b t).mpr ht) (congrFun dead t)
  have same : keys V = Both V := by
    ext t
    simp [keys,Both,tie]
  have big := h.separate hq b nz
  have dead := h.collapse hq b (by rw [same]; omega)
  rw [h.all_if_empty hq b dead,Finset.card_univ,ZMod.card]

theorem Frame.unpaired (h : Frame q U V d x) (hq : IsPrimitiveRoot q 14) :
    layer V false ≠ layer V true := by
  intro tie
  have e := h.toLive.paired_forces hq tie false
  have o := h.toLive.paired_forces hq tie true
  have u := Finset.card_pos.mpr h.hit
  have v := Finset.card_pos.mpr h.other
  have c := card_layers U
  have k := card_layers V
  rw [tie] at k
  have total := h.total
  omega

theorem pair_zero (x : Axis) (a : Bool) (dead : combine x a = 0) (t : K) :
    part x false t ≠ 0 ↔ part x true t ≠ 0 := by
  have v := congrFun dead t
  cases a
  · change part x false t + part x true t = 0 at v
    have e : part x false t = -part x true t := by
      rw [← zero_sub]
      exact eq_sub_iff_add_eq.mpr v
    simp [e]
  · change part x false t - part x true t = 0 at v
    rw [sub_eq_zero.mp v]

theorem Frame.short (h : Frame q U V d x) (hq : IsPrimitiveRoot q 14) (a : Bool) :
    (layer U a).card < (keys V).card := by
  by_contra large
  have zero := h.toLive.collapse hq a (by omega)
  apply h.unpaired hq
  ext t
  rw [← h.flip.toLive.part_at false,← h.flip.toLive.part_at true]
  exact pair_zero x a zero t

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
