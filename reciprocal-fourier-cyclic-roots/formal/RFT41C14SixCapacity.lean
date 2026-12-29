module

public import RFT41C14SixBasic

public section

/- Reuse the singleton rank factorisation on its actual supports, not a one-relation upper bound
on nullity. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

variable {i j m b : ℕ}

theorem overlap_balance (U : Side) :
    (major U ∪ minor U).card+(major U ∩ minor U).card=U.card := by
  rw [Finset.card_union_add_card_inter,major,minor,key_sum]

theorem signed_at (hq : IsPrimitiveRoot q 14) (U V : Side) :
    actual q (U,V)<U.card ↔ Signed (-q) (major U) (minor U) (major V) (minor V) :=
  oriented hq (mark U) (mark V)

theorem exact_one {P : Prop} (s : U.card=6) (g : 6≤V.card)
    (lo : 5≤actual q (U,V)) (cut : actual q (U,V)<U.card ↔ P) :
    loss q U V=tag P := by
  change ((min U.card V.card-actual q (U,V):ℕ):ℤ) = _
  by_cases p : P
  · have h := cut.mpr p
    rw [tag,ite_eq_left p]
    omega
  · have h : ¬actual q (U,V)<U.card := fun a => p (cut.mp a)
    rw [tag,ite_eq_right p]
    omega

theorem single_room (hq : IsPrimitiveRoot q 14) (s : U.card=6)
    (v : shape m 1 V) (big : 5 ≤ m)
    (room : (major U ∪ minor U).card ≤ m) :
    loss q U V=Seven.clipped (major U) (minor U) := by
  have bal := overlap_balance U
  have count := v.size
  change ((min U.card V.card-actual q (U,V):ℕ):ℤ)=_
  unfold Seven.clipped
  by_cases hit : (major U ∩ minor U).Nonempty
  · have up := Seven.singleton_upper hq U V (mark U) (mark V) v.bits.2
    change actual q (U,V) ≤ (major U ∪ minor U).card+1 at up
    have down := Seven.single_lower hq (mark U) (mark V) v.bits.2
      (show (major U ∪ minor U).card ≤ width V (mark V) by rw [v.bits.1]; exact room) hit
    unfold major minor at down
    rw [glue_back] at down
    change (major U ∪ minor U).card+1 ≤ actual q (U,V) at down
    have pos := Finset.card_pos.mpr hit
    omega
  · have z : (major U ∩ minor U).card=0 := by
      have np : ¬0<(major U ∩ minor U).card := fun a => hit (Finset.card_pos.mp a)
      omega
    have full : ¬ actual q (U,V)<U.card := by
      rw [signed_at hq,row_cut hq (X:=major U) (Y:=minor U) (M:=major V) (N:=minor V)
        (by rw [v.sizes.1]; exact room),z]
      omega
    omega

theorem single_six (hq : IsPrimitiveRoot q 14) (s : i+j=6)
    (big : 6≤m) : priced q i j m 1 [(Seven.clipped,flat)] := by
  intro U V u v
  have card := u.size.trans s
  have bal := overlap_balance U
  simp only [value,atKeys,flat,mul_one,add_zero]
  exact single_room hq card v (by omega) (by omega)

theorem double_room (hq : IsPrimitiveRoot q 14) (u : shape 3 3 U)
    (v : shape m 2 V) (big : 4≤m)
    (room : (major U ∪ minor U).card ≤ m) :
    loss q U V=atKeys U inside := by
  have lo := sorted_rank hq U V
  change min (large U) (large V)+min (small U) (small V) ≤ actual q (U,V) at lo
  rw [u.1,u.2,v.1,v.2] at lo
  have t := v.size
  change loss q U V=tag (minor U ⊆ major U)
  apply exact_one (q:=q) (V:=V) u.size (by omega) (by omega)
  rw [signed_at hq,row_cut hq (X:=major U) (Y:=minor U) (M:=major V) (N:=minor V)
        (by rw [v.sizes.1]; exact room),v.sizes.2,
    ← Seven.common_full,u.sizes.2]
  omega

theorem double_six (hq : IsPrimitiveRoot q 14) :
    priced q 3 3 6 2 [(inside,flat)] := by
  intro U V u v
  have card := u.size
  have bal := overlap_balance U
  simp only [value,atKeys,flat,mul_one,add_zero]
  exact double_room hq u v (by decide) (by omega)

end RF.T41.Fourteen.Rows.SixTally
