module

public import RFT41C14SevenConverse

public section

/- The one-common-key condition on 4+3 rows is independent of either physical parity bit. The
two short row dyads force opposite (not identical) gap assignments. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

variable {h e i j a b y z : I}

theorem single_iff (hq : IsPrimitiveRoot q 14)
    (s : Single X Y h e i j) (ab : a≠b) (miss : Mᶜ={a,b})
    (yz : y≠z) (short : N={y,z}) :
    Signed (-q) X Y M N ↔ Matched M N ∧
      Rule (offset h e i) (offset h e j) (b-a) (y-z) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp := seven_root hq
  have dn := mul_ne_zero (by decide : (4:I)≠0) (sub_ne_zero.mpr s.distinct.1)
  have na := mul_ne_zero dn (sub_ne_zero.mpr ab.symm)
  have nb := mul_ne_zero dn (sub_ne_zero.mpr yz)
  obtain ⟨u0,u1,_,_,uv⟩ := s.offsets
  rw [one_border hq s ab miss yz short,fee_clear hp s ab yz,clear_iff miss short,
    tail_iff hp s.distinct.1 i j a b y z (half_gap h e),
    mark_iff hp na nb u0 u1 uv,axis_iff dn uv,rule_scale dn,
    Matched,pair_total yz short,pair_total ab miss,and_assoc]

/-- One missing and one shared residue with the two specified normalized offsets. -/
@[expose] def ShortArm (t : I) (X Y : Finset I) :=
  ∃ h e i j, Single X Y h e i j ∧ AtPair (offset h e i) (offset h e j) t

/-- Matched pairs whose spacings differ by a factor of two up to sign. -/
@[expose] def LongArm (l : Bool) (M N : Finset I) :=
  ∃ a b y z : I, a≠b ∧ Mᶜ={a,b} ∧ y≠z ∧ N={y,z} ∧ Matched M N ∧
    (if l then Twice (b-a) (y-z) else Twice (y-z) (b-a))

/-- Two allowed combinations of the short offsets and longer pair spacings. -/
@[expose] def OneProfile (X Y M N : Finset I) :=
  (ShortArm 2 X Y ∧ LongArm true M N) ∨ (ShortArm (-1) X Y ∧ LongArm false M N)

theorem short_overlap {t : I} (p : ShortArm t X Y) : (X ∩ Y).card=1 := by
  obtain ⟨_,_,_,_,s,_⟩ := p
  rw [s.common,Finset.card_singleton]

theorem one_overlap (p : OneProfile X Y M N) : (X ∩ Y).card=1 := by
  rcases p with ⟨a,_⟩|⟨a,_⟩ <;> exact short_overlap a

theorem one_test (hq : IsPrimitiveRoot q 14)
    (x4 : X.card=4) (y3 : Y.card=3) (m5 : M.card=5) (n2 : N.card=2)
    (u1 : (X ∩ Y).card=1) :
    Signed (-q) X Y M N ↔ OneProfile X Y M N := by
  constructor
  · intro s
    obtain ⟨h,e,i,j,one⟩ := get_single x4 y3 u1
    have two : (Mᶜ : Finset I).card=2 := by
      rw [Finset.card_compl,m5,show Fintype.card I=7 by decide]
    obtain ⟨a,b,ab,miss⟩ := Finset.card_eq_two.mp two
    obtain ⟨y,z,yz,short⟩ := Finset.card_eq_two.mp n2
    obtain ⟨m,rad⟩ := (single_iff hq one ab miss yz short).mp s
    rcases rad with ⟨p,w⟩|⟨p,w⟩
    · exact Or.inl ⟨⟨h,e,i,j,one,p⟩,a,b,y,z,ab,miss,yz,short,m,w⟩
    · exact Or.inr ⟨⟨h,e,i,j,one,p⟩,a,b,y,z,ab,miss,yz,short,m,w⟩
  · rintro (⟨⟨h,e,i,j,one,p⟩,a,b,y,z,ab,miss,yz,short,m,w⟩|
      ⟨⟨h,e,i,j,one,p⟩,a,b,y,z,ab,miss,yz,short,m,w⟩)
    · exact (single_iff hq one ab miss yz short).mpr ⟨m,Or.inl ⟨p,w⟩⟩
    · exact (single_iff hq one ab miss yz short).mpr ⟨m,Or.inr ⟨p,w⟩⟩

end RF.T41.Fourteen.Rows.Seven
