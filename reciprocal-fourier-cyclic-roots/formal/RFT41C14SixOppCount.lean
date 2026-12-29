module

public import RFT41C14SixOpposite

public section

/- Opposite rows give exactly 42 actual tied inputs. Compute the omitted dyad sum for the 10
frame using the whole key field, not an assumption of symmetry on holes. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

/-- Indicator of two triples with a common centre and equal sums. -/
@[expose] def oppFee := accepts Six.Opposite12

/-- Extract the common residue and remove it from each layer. -/
def readOpp (p : Layers) : OppAddress :=
  let h := total (p.1 ∩ p.2)
  (h,p.1.erase h,p.2.erase h)

theorem roundOpp (a : OppAddress) (ok : allowedOpp a) : readOpp (encodeOpp a)=a := by
  obtain ⟨h,D,T⟩ := a
  obtain ⟨_,_,hit,_,_,d,t⟩ := opp_data (h:=h) (D:=D) (T:=T) ok
  simp only [readOpp,encodeOpp,hit,show total {h}=h by simp [total],
    Finset.erase_insert d,Finset.erase_insert t]

theorem countOpp : bill 3 3 oppFee=42 := by
  have sizes (a : OppAddress) (p : allowedOpp a) :
      (encodeOpp a).1.card=3 ∧ (encodeOpp a).2.card=3 := by
    obtain ⟨h,D,T⟩ := a
    have e := opp_data (h:=h) (D:=D) (T:=T) p
    exact ⟨e.1,e.2.1⟩
  have inj (a b : OppAddress) (p : allowedOpp a) (r : allowedOpp b)
      (eq : encodeOpp a=encodeOpp b) : a=b := by
    rw [← roundOpp a p,← roundOpp b r,eq]
  have price : keyMass 3 3 oppFee=keyMass 3 3 (accepts (codeHit allowedOpp encodeOpp)) := by
    unfold keyMass
    refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
    by_cases h : X.card=3 ∧ Y.card=3
    · exact congrArg (fun z : ℤ => tag (X.card=3 ∧ Y.card=3)*z)
        (same_tag (opp_index h.1 h.2))
    · rw [tag,ite_eq_right h,zero_mul,zero_mul]
  rw [bill,price,code_mass allowedOpp encodeOpp sizes inj,allowed_count]
  norm_num

theorem key_field_total : total (Finset.univ : Finset I)=0 := by
  let neg : I ≃ I := ⟨fun x => -x,fun x => -x,fun x => neg_neg x,fun x => neg_neg x⟩
  have s := Equiv.sum_comp neg (fun i : I => i)
  change (∑ i : I,-i)=∑ i : I,i at s
  rw [Finset.sum_neg_distrib] at s
  change -(total Finset.univ)=total Finset.univ at s
  have two (z : I) : 4*(2*z)=z := by rw [← mul_assoc,show (4:I)*2=1 by decide,one_mul]
  rw [← two (total Finset.univ)]
  linear_combination -4*s

theorem total_holes (P : Finset I) : total P + total Pᶜ=0 := by
  have cover : P ∪ Pᶜ=Finset.univ := by ext i; simp
  have sep : Disjoint P Pᶜ :=
    Finset.disjoint_left.mpr (fun _ a b => Finset.mem_compl.mp b a)
  have h := key_field_total
  unfold total at h ⊢
  rw [← cover,Finset.sum_union sep] at h
  exact h

theorem opposite_holes {h : I} (hit : X ∩ Y={h})
    (sx : total X=3*h) (sy : total Y=3*h) :
    total (X ∪ Y)ᶜ=2*h := by
  obtain ⟨p,r⟩ := Finset.mem_inter.mp (show h ∈ X ∩ Y by rw [hit]; simp)
  have cut : total (Y.erase h)+h=total Y := by
    calc
      _ = total (insert h (Y.erase h)) := by
        unfold total
        rw [Finset.sum_insert (by simp : h ∉ Y.erase h),add_comm]
      _ = _ := by rw [Finset.insert_erase r]
  have sep : Disjoint X (Y.erase h) := by
    refine Finset.disjoint_left.mpr ?_
    intro i x y
    have e := Finset.mem_inter.mpr ⟨x,(Finset.mem_erase.mp y).2⟩
    rw [hit,Finset.mem_singleton] at e
    exact (Finset.mem_erase.mp y).1 e
  have cover_eq : X ∪ Y=X ∪ Y.erase h := by
    ext i
    have b : i=h → i ∈ X := fun e => e.symm ▸ p
    simp only [Finset.mem_union,Finset.mem_erase]
    tauto
  have join : total (X ∪ Y)=total X+total (Y.erase h) := by
    unfold total
    rw [cover_eq,Finset.sum_union sep]
  have cover := total_holes (X ∪ Y)
  have mod7 : (7:I)*h=0 := by rw [show (7:I)=0 by decide,zero_mul]
  linear_combination cover-join-sx-cut-sy-mod7

end RF.T41.Fourteen.Rows.SixTally
