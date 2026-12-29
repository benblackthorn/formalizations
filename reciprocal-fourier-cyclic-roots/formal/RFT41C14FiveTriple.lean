module

public import RFT41C14FiveCenter

public section

/- The two disjoint target layers form an ordered pair. Its first layer fixes the complement of
the second; there is no extra choice of a target parity orientation. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Five
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {X Y M N : Finset I} {h : I}

/-- Complement of the triple with its mean adjoined. -/
@[expose] def companion (X : Finset I) : Finset I := (insert (mean X) X)ᶜ
/-- The first triple avoids its mean and the second is its companion. -/
@[expose] def Opposite (X Y : Finset I) : Prop := Free X ∧ Y=companion X

theorem opposite_data (o : Opposite X Y) :
    X.card=3 ∧ Y.card=3 ∧ Disjoint X Y := by
  obtain ⟨⟨a,b⟩,rfl⟩ := o
  refine ⟨a,?_,?_⟩
  · rw [companion,Finset.card_compl,Finset.card_insert_of_notMem b,a,
        show Fintype.card I=7 by decide]
  · refine Finset.disjoint_left.mpr ?_
    intro i hi hit
    exact Finset.mem_compl.mp hit (Finset.mem_insert.mpr (.inr hi))

theorem unequal (o : Opposite X Y) : X≠Y := by
  obtain ⟨a,_,sep⟩ := opposite_data o
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  intro eq
  exact Finset.disjoint_left.mp sep hi (eq ▸ hi)

theorem twins_center (w : Twins X Y h) :
    total X=3*h ∧ total Y=3*h ↔ Opposite X Y := by
  constructor
  · rintro ⟨b,_⟩
    have eq := (mean_iff X h).mp b
    refine ⟨⟨w.x3,by rw [← eq]; exact w.miss.1⟩,?_⟩
    rw [companion,← eq]
    ext i
    have no : i ∈ X → i ∈ Y → False := fun x y => Finset.disjoint_left.mp w.sep x y
    have hole : i ∉ X ∪ Y ↔ i=h := by
      rw [← Finset.mem_compl,w.hole,Finset.mem_singleton]
    rw [Finset.mem_union] at hole
    rw [Finset.mem_compl,Finset.mem_insert]
    tauto
  · rintro ⟨_,e⟩
    have hit := w.miss.2
    rw [e,companion,Finset.mem_compl,not_not,Finset.mem_insert] at hit
    have bal := (mean_iff X h).mpr (hit.resolve_right w.miss.1)
    have odd := w.odd (fun a => a) (fun _ => rfl) rfl
    have base (T : Finset I) (c : T.card=3) :
        part (fun a => a) h 1 T=total T-3*h := by
      simp [part,total,Finset.sum_sub_distrib,c,nsmul_eq_mul]
    rw [base X w.x3,base Y w.y3,bal,sub_self,zero_add] at odd
    exact ⟨bal,sub_eq_zero.mp odd⟩

theorem triple_profile (hq : IsPrimitiveRoot q 14)
    (m4 : M.card=4) (n1 : N.card=1) (x3 : X.card=3) (y3 : Y.card=3) :
    Signed (-q) M N X Y ↔ X=Y ∨ Far M N ∧ Opposite X Y := by
  by_cases hit : (X ∩ Y).Nonempty
  · rw [paired_triples hq m4 n1 x3 y3 hit]
    constructor
    · exact Or.inl
    · rintro (eq|⟨_,o⟩)
      · exact eq
      obtain ⟨i,hi⟩ := hit
      obtain ⟨ix,iy⟩ := Finset.mem_inter.mp hi
      exact (Finset.disjoint_left.mp (opposite_data o).2.2 ix iy).elim
  · have sep : Disjoint X Y := by
      refine Finset.disjoint_left.mpr ?_
      exact fun x a b => hit ⟨x,Finset.mem_inter.mpr ⟨a,b⟩⟩
    have ne : X≠Y := by
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      intro eq
      exact Finset.disjoint_left.mp sep hi (eq ▸ hi)
    have sz : ((X ∪ Y)ᶜ : Finset I).card=1 := by
      rw [Finset.card_compl,Finset.card_union_of_disjoint sep,x3,y3,
        show Fintype.card I=7 by decide]
    obtain ⟨h,H⟩ := singleton sz
    obtain ⟨n,rfl⟩ := singleton n1
    have w : Twins X Y h := ⟨x3,y3,sep,H⟩
    rw [plateau_iff hq m4 w n,plateau_center (seven_root hq) w m4,twins_center w]
    simp only [ne,false_or]

/-- Each of the two parity layers has three labels. -/
@[expose] def DoubleTriple (V : Side) : Prop := width V false=3 ∧ width V true=3
/-- Odd residues form the companion of the mean-avoiding even triple. -/
@[expose] def Complementary (V : Side) : Prop := Opposite (keys V false) (keys V true)

theorem triple_rank (hq : IsPrimitiveRoot q 14) {r : Bool} {U V : Side}
    (a : Wing 5 r U) (b : DoubleTriple V) :
    actual q (U,V)=if Same V ∨ Away r U ∧ Complementary V then 4 else 5 := by
  have s := width_sum U r
  rw [a.1,a.2] at s
  have m4 : width U r=4 := by omega
  have p := triple_profile hq (M:=keys U r) (N:=keys U (!r))
    (X:=keys V false) (Y:=keys V true)
    (by rw [keys_card,m4]) (by rw [keys_card,a.2])
    (by rw [keys_card,b.1]) (by rw [keys_card,b.2])
  have eq : actual q (U,V)<5 ↔ Same V ∨ Away r U ∧ Complementary V := by
    rw [← a.1,oriented hq r false]
    exact p
  have lo := paired_bound hq U V r false
  change min (width U r) (width V false)+min (width U (!r)) (width V true) ≤
      actual q (U,V) at lo
  rw [m4,a.2,b.1,b.2] at lo
  have hi : actual q (U,V) ≤ U.card := by
    simpa [actual] using Matrix.rank_le_card_height (physical q U V)
  rw [a.1] at hi
  split_ifs with d
  · have drop := eq.mpr d
    omega
  · have nd : ¬ actual q (U,V)<5 := fun h => d (eq.mp h)
    omega

end RF.T41.Fourteen.Rows.Five
