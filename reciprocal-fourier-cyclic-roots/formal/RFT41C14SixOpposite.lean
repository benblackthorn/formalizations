module

public import RFT41C14SixApartPrice

public section

/- Encode a centered pair of three-key layers by its physical shared key and its two ordered
strict dyads. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

/-- Common residue and two sets of remaining positions. -/
abbrev OppAddress := I × Finset I × Finset I
/-- Two marked pairs centred at the chosen residue with the required matching. -/
@[expose] def allowedOpp (a : OppAddress) :=
  (a.2.1.card=2 ∧ total a.2.1=2*a.1) ∧
  a.2.2.card=2 ∧ Seven.Matched a.2.1ᶜ a.2.2
/-- Restore the common residue in both layers of the address. -/
@[expose] def encodeOpp (a : OppAddress) : Layers :=
  (insert a.1 a.2.1,insert a.1 a.2.2)

theorem allowed_count : (∑ a : OppAddress,tag (allowedOpp a))=42 := by
  have per (h : I) (D : Finset I) :
      (∑ T : Finset I, tag (allowedOpp (h,D,T))) =
        tag (D.card=2 ∧ total D=2*h)*2 := by
    have cell (T : Finset I) : tag (allowedOpp (h,D,T))=
        tag (D.card=2 ∧ total D=2*h)*tag (T.card=2 ∧ Seven.Matched Dᶜ T) :=
      tag_and _ _
    simp_rw [cell,← Finset.mul_sum]
    by_cases d : D.card=2
    · have m : (Dᶜ:Finset I).card=5 := by
        rw [Finset.card_compl,d,show Fintype.card I=7 by decide]
      rw [Seven.matched_per _ m]
    · simp [tag,d]
  have at_h (h : I) : (∑ x : Finset I × Finset I, tag (allowedOpp (h,x)))=6 := by
    rw [Fintype.sum_prod_type]
    simp_rw [per]
    rw [← Finset.sum_mul,dyad_count]
    norm_num
  rw [Fintype.sum_prod_type]
  simp_rw [at_h]
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card I=7 by decide,nsmul_eq_mul]
  norm_num

theorem add_center {h : I} {D : Finset I} (d : D.card=2) (s : total D=2*h) :
    h ∉ D ∧ (insert h D).card=3 ∧ total (insert h D)=3*h := by
  have no : h ∉ D := by rw [(mid_iff D h).mp s]; exact mid_absent d
  refine ⟨no,?_,?_⟩
  · rw [Finset.card_insert_of_notMem no,d]
  · change (∑ z ∈ insert h D,z)=_
    rw [Finset.sum_insert no]
    change h+total D=_
    rw [s]
    ring

theorem cut_center {h : I} (x : X.card=3) (mem : h ∈ X) (s : total X=3*h) :
    (X.erase h).card=2 ∧ total (X.erase h)=2*h := by
  constructor
  · rw [Finset.card_erase_of_mem mem,x]
  · have no : h ∉ X.erase h := by simp
    have e : h + total (X.erase h)=total X := by
      calc
        _ = total (insert h (X.erase h)) := by unfold total; rw [Finset.sum_insert no]
        _ = total X := by rw [Finset.insert_erase mem]
    linear_combination e+s

theorem one_key {h : I} {D T : Finset I} (d : Disjoint D T) :
    insert h D ∩ insert h T={h} := by
  ext z
  have no : z ∈ D → z ∈ T → False := fun p q => Finset.disjoint_left.mp d p q
  simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem opp_data {h : I} {D T : Finset I} (g : allowedOpp (h,D,T)) :
    (insert h D).card=3 ∧ (insert h T).card=3 ∧
    insert h D ∩ insert h T={h} ∧ total (insert h D)=3*h ∧
    total (insert h T)=3*h ∧ h ∉ D ∧ h ∉ T := by
  change (D.card=2 ∧ total D=2*h) ∧ T.card=2 ∧ Seven.Matched Dᶜ T at g
  obtain ⟨⟨a,b⟩,c,sub,eq⟩ := g
  rw [compl_compl,b] at eq
  have sep : Disjoint D T :=
    Finset.disjoint_left.mpr (fun _ p t => Finset.mem_compl.mp (sub t) p)
  obtain ⟨d,r,p⟩ := add_center a b
  obtain ⟨t,s,q⟩ := add_center c eq
  exact ⟨r,s,one_key sep,p,q,d,t⟩

theorem opp_index (x : X.card=3) (y : Y.card=3) :
    Six.Opposite12 X Y ↔ codeHit allowedOpp encodeOpp X Y := by
  constructor
  · rintro ⟨h,hit,r,s⟩
    obtain ⟨p,q⟩ := Finset.mem_inter.mp (show h ∈ X ∩ Y by rw [hit]; simp)
    obtain ⟨a,b⟩ := cut_center x p r
    obtain ⟨c,d⟩ := cut_center y q s
    have inc : Y.erase h ⊆ (X.erase h)ᶜ := by
      intro i hi
      apply Finset.mem_compl.mpr
      intro bad
      have v := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp bad).2,(Finset.mem_erase.mp hi).2⟩
      rw [hit,Finset.mem_singleton] at v
      exact (Finset.mem_erase.mp hi).1 v
    refine ⟨(h,X.erase h,Y.erase h),⟨⟨a,b⟩,c,inc,?_⟩,?_⟩
    · change total (Y.erase h)=total ((X.erase h)ᶜ : Finset I)ᶜ
      rw [compl_compl,d,b]
    · simp [encodeOpp,Finset.insert_erase p,Finset.insert_erase q]
  · rintro ⟨⟨h,D,T⟩,g,e⟩
    obtain ⟨_,_,hit,r,s,_⟩ := opp_data g
    change (insert h D,insert h T)=(X,Y) at e
    obtain ⟨p,q⟩ := Prod.mk.inj e
    rw [← p,← q]
    exact ⟨h,hit,r,s⟩

end RF.T41.Fourteen.Rows.SixTally
