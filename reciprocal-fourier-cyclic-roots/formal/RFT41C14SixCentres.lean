module

public import RFT41C14SixEnds

public section

/- Recover the omitted input key from the literal minority layer, with no choice of a sign or
its complement. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

/-- Four times the residue sum, the midpoint for a pair. -/
@[expose] def mid (T : Finset I) : I := 4*total T

theorem mid_eq (T : Finset I) : 2*mid T=total T := by
  rw [mid,← mul_assoc,show (2:I)*4=1 by decide,one_mul]

theorem mid_iff (T : Finset I) (n : I) : total T=2*n ↔ n=mid T := by
  constructor
  · intro e
    rw [mid,e,← mul_assoc,show (4:I)*2=1 by decide,one_mul]
  · intro e
    rw [e,mid_eq]

theorem mid_absent (y : Y.card=2) : mid Y ∉ Y := by
  obtain ⟨a,b,ne,pair⟩ := Finset.card_eq_two.mp y
  have s := mid_eq Y
  rw [pair_total ne pair] at s
  intro mem
  have both : mid Y=a ∨ mid Y=b := by
    simpa only [pair,Finset.mem_insert,Finset.mem_singleton] using mem
  rcases both with h|h
  · exact ne (by linear_combination s-2*h)
  · exact ne (by linear_combination 2*h-s)

/-- The first layer complements the second enlarged by its missing centre. -/
@[expose] def centred (f : Finset I → I) (X Y : Finset I) : Prop :=
  f Y ∉ Y ∧ X=(insert (f Y) Y)ᶜ

theorem apart_of_centred {f : Finset I → I} (a : centred f X Y) : Disjoint X Y := by
  rw [a.2]
  exact Finset.disjoint_left.mpr (fun i h y => Finset.mem_compl.mp h
    (by simp [y]))

theorem row_iff {f : Finset I → I} {c : I}
    (identity : ∀ h : I, total Y=c*h ↔ h=f Y)
    (sep : Disjoint X Y) :
    centred f X Y ↔ ∃ h : I, (X ∪ Y)ᶜ={h} ∧ total Y=c*h := by
  constructor
  · rintro ⟨no,eq⟩
    refine ⟨f Y,?_,(identity _).mpr rfl⟩
    rw [eq]
    ext i
    simp only [Finset.mem_compl,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    by_cases h : i=f Y
    · simp [h,no]
    · tauto
  · rintro ⟨h,miss,cnt⟩
    rw [(identity _).mp cnt] at miss
    have mem : f Y ∈ (X ∪ Y)ᶜ := by rw [miss]; simp
    have no := Finset.mem_compl.mp mem
    refine ⟨fun a => no (Finset.mem_union.mpr (.inr a)),?_⟩
    ext i
    have e : i ∉ X ∪ Y ↔ i=f Y := by
      rw [← Finset.mem_compl,miss,Finset.mem_singleton]
    have d : i ∈ X → i ∈ Y → False := fun a b => Finset.disjoint_left.mp sep a b
    simp only [Finset.mem_union] at e
    simp only [Finset.mem_compl,Finset.mem_insert]
    tauto

theorem centred_mass (i j : ℕ) (sum : i+j=6) (f : Finset I → I) :
    keyMass i j (accepts (centred f))=
      ∑ Y : Finset I, tag (Y.card=j ∧ f Y ∉ Y) := by
  have cell (X Y : Finset I) :
      tag (X.card=i ∧ Y.card=j)*accepts (centred f) X Y =
        tag ((Y.card=j ∧ f Y ∉ Y) ∧ X=(insert (f Y) Y)ᶜ) := by
    rw [accepts,← tag_and]
    apply same_tag
    constructor
    · rintro ⟨⟨_,y⟩,no,e⟩
      exact ⟨⟨y,no⟩,e⟩
    · rintro ⟨⟨y,no⟩,e⟩
      refine ⟨⟨?_,y⟩,no,e⟩
      rw [e,Finset.card_compl,Finset.card_insert_of_notMem no,
        show Fintype.card I=7 by decide]
      omega
  rw [keyMass,Finset.sum_comm]
  simp_rw [cell,tag_index]

theorem dyad_rows : bill 4 2 (accepts (centred mid))=42 := by
  have cell (Y : Finset I) :
      tag (Y.card=2 ∧ mid Y ∉ Y)=tag (Y.card=2) :=
    same_tag ⟨And.left,fun y => ⟨y,mid_absent y⟩⟩
  rw [bill,centred_mass 4 2 (by decide)]
  simp_rw [cell]
  rw [size_sum]
  norm_num [Nat.choose]

theorem coset_rows : bill 3 3 (accepts (centred Five.mean))=14 := by
  rw [bill,centred_mass 3 3 (by decide),ite_eq_left rfl,one_mul]
  exact Five.free_count

end RF.T41.Fourteen.Rows.SixTally
