module

public import RFT41C14SixCentres

public section

/- A dyad missing from the five-key majority layer has one midpoint and two keys at half-gap
ratio ±3. The latter are the old spread false since 4=−3 in the key field. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

/-- Map from a residue subset to another residue subset. -/
abbrev Gate := Finset I → Finset I
/-- Singleton containing the midpoint of the given pair. -/
@[expose] def pivot (D : Finset I) : Finset I := {mid D}
/-- Dilation by four about the midpoint of a pair. -/
@[expose] def widePair (D : Finset I) := Seven.spread false D
/-- The second layer lies in the image of the omitted residues. -/
@[expose] def sent (G : Gate) (M N : Finset I) : Prop := N ⊆ G Mᶜ

theorem span_size (l : Bool) (n : N.card=2) : (Seven.spread l N).card=2 := by
  obtain ⟨y,z,yz,p⟩ := Finset.card_eq_two.mp n
  obtain ⟨s,d⟩ := Seven.spread_data l yz p
  obtain ⟨ne,_⟩ := Seven.spread_clear l yz s d
  exact Finset.card_eq_two.mpr ⟨_,_,ne,Seven.spread_pair l p⟩

theorem mid_shift {c d : I} (n : N.card=2) (p : N={c+d,c-d}) : mid N=c := by
  have ne : c+d≠c-d := by
    intro e
    rw [p,e] at n
    simp at n
  symm
  apply (mid_iff N c).mp
  rw [pair_total ne p]
  ring

theorem spread_shift (l : Bool) {c d : I}
    (n : N.card=2) (p : N={c+d,c-d}) :
    Seven.spread l N={c-Seven.dial l*d,c+Seven.dial l*d} := by
  have mid' : 4*total N=c := mid_shift n p
  rw [Seven.spread_pair l p]
  dsimp only [Seven.spreadKey]
  rw [mid',show c+Seven.dial l*((c-d)-c)=c-Seven.dial l*d by ring,
     show c+Seven.dial l*((c+d)-c)=c+Seven.dial l*d by ring]

theorem wide_shift {c d : I} (n : N.card=2) (p : N={c+d,c-d}) :
    widePair N={c+3*d,c-3*d} := by
  rw [widePair,spread_shift false n p,show Seven.dial false= -(3:I) by decide,
    neg_mul,sub_neg_eq_add,← sub_eq_add_neg]

theorem gate_fee {G : Gate} {k : ℕ} (slots : ∀ D : Finset I, D.card=2 → (G D).card=k)
    (j : ℕ) :
    keyMass 5 j (accepts (sent G))=((7:ℕ).choose 5:ℤ)*(k.choose j:ℤ) := by
  have row (M : Finset I) :
      (∑ N : Finset I, tag (M.card=5 ∧ N.card=j)*accepts (sent G) M N)=
        tag (M.card=5)*(k.choose j:ℤ) := by
    have cell (N : Finset I) : tag (M.card=5 ∧ N.card=j)*accepts (sent G) M N =
        tag (M.card=5)*tag (N.card=j ∧ N ⊆ G Mᶜ) := by
      rw [accepts,sent,tag_and,tag_and,mul_assoc]
    simp_rw [cell,← Finset.mul_sum]
    by_cases w : M.card=5
    · rw [subset_count k j _ (slots Mᶜ ((Seven.two_missing M).mp w))]
    · simp [tag,w]
  unfold keyMass
  simp_rw [row]
  rw [← Finset.sum_mul,size_sum]

theorem pivot_51 : bill 5 1 (accepts (sent pivot))=42 := by
  rw [bill,gate_fee (G:=pivot) (k:=1) (fun D _ => Finset.card_singleton _) 1]
  norm_num [Nat.choose]

theorem wide_51 : bill 5 1 (accepts (sent widePair))=84 := by
  rw [bill,gate_fee (G:=widePair) (k:=2) (fun D p => span_size false p) 1]
  norm_num [Nat.choose]

theorem wide_52 : bill 5 2 (accepts (sent widePair))=42 := by
  rw [bill,gate_fee (G:=widePair) (k:=2) (fun D p => span_size false p) 2]
  norm_num [Nat.choose]

end RF.T41.Fourteen.Rows.SixTally
