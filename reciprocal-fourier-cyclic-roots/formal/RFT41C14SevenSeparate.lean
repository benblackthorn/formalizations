module

public import RFT41C14SevenGuard

public section

/- Characteristic-zero converse for the zero-row- overlap exception at width seven. Only ratios
of nonzero differences are split in the scalar proof; no selected mask or root is evaluated. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five
open RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q ψ : ℂ} {X Y M N : Finset I} {a b y z : I}

private theorem same_orbit (F : I → ℂ) (neg : ∀ r, F (-r)=F r)
    (turn : ∀ r, F (2*r)=F r) {i j : I} (nz : i≠0) (nj : j≠0) : F i=F j := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have unit : ∀ t : I, t≠0 → t=1 ∨ t= -1 ∨ t=2 ∨ t= -2 ∨ t=4 ∨ t= -4 := by decide
  have r : j=j/i*i := (div_mul_cancel₀ j nz).symm
  have four : F (4*i)=F i := by rw [show 4*i=2*(2*i) by ring,turn,turn]
  have h := unit (j/i) (div_ne_zero nj nz)
  rw [r]
  rcases h with e|e|e|e|e|e
  · rw [e,one_mul]
  · rw [e,neg_one_mul,neg]
  · rw [e,turn]
  · rw [e,neg_mul,neg,turn]
  · rw [e,four]
  · rw [e,neg_mul,neg,four]

theorem product_converse (hp : IsPrimitiveRoot ψ 7) (free : Free Y)
    (c : Clear a b y z) (center : y+z=a+b) :
    Q ψ Y (y-a)*Q ψ Y (z-b)=Q ψ Y (y-b)*Q ψ Y (z-a) := by
  let m := mean Y
  have bal : total Y=3*m := (mean_iff Y m).mpr rfl
  let H := fun j => part (wave ψ) m j Y
  have turn (j : I) : H (2*j)=H j := cyclic_part _ j free.1 free.2 bal
  let D := fun j => H j * H (-j)
  have neg (j : I) : D (-j)=D j := by unfold D; rw [neg_neg,mul_comm]
  have rot (j : I) : D (2*j)=D j := by
    unfold D
    rw [show -(2*j)=2*(-j) by ring,turn,turn]
  apply (same_sum hp Y m (show (y-a)+(z-b)=(y-b)+(z-a) by ring)).mpr
  rw [blend_wave hp,blend_wave hp,
    show z-b= -(y-a) by linear_combination center,
    show z-a= -(y-b) by linear_combination center]
  exact same_orbit D neg rot (sub_ne_zero.mpr c.ya) (sub_ne_zero.mpr c.yb)

/-- The smaller set lies inside the larger one and has the sum of its complement. -/
@[expose] def Matched (M N : Finset I) : Prop := N ⊆ M ∧ total N=total Mᶜ

theorem separate_iff (hq : IsPrimitiveRoot q 14)
    (x4 : X.card=4) (y3 : Y.card=3) (m5 : M.card=5) (n2 : N.card=2)
    (sep : Disjoint X Y) :
    Signed (-q) X Y M N ↔ Free Y ∧ Matched M N := by
  have hp := seven_root hq
  have two : (Mᶜ : Finset I).card=2 := by
    rw [Finset.card_compl,m5,show Fintype.card I=7 by decide]
  obtain ⟨a,b,ab,miss⟩ := Finset.card_eq_two.mp two
  obtain ⟨y,z,yz,short⟩ := Finset.card_eq_two.mp n2
  rw [cross_iff hq x4 y3 sep ab miss short,Matched,← clear_iff miss short,
      pair_total yz short,pair_total ab miss]
  constructor
  · intro e
    have clear := cross_clear hp y3 ab yz e
    have result := product_guard hp y3 ab yz ((clean_product _ _ clear).mp e)
    exact ⟨result.1,clear,result.2⟩
  · rintro ⟨free,clear,center⟩
    exact (clean_product _ _ clear).mpr (product_converse hp free clear center)

/-- Four labels in the chosen parity and three in the other. -/
@[expose] def FourThree (r : Bool) (U : Side) : Prop :=
  width U r=4 ∧ width U (!r)=3
/-- Five labels in the chosen parity and two in the other. -/
@[expose] def FiveTwo (e : Bool) (V : Side) : Prop :=
  width V e=5 ∧ width V (!e)=2

theorem card_43 {U : Side} {r : Bool} (a : FourThree r U) : U.card=7 := by
  have h := width_sum U r
  rw [a.1,a.2] at h
  exact h.symm

theorem card_52 {V : Side} {e : Bool} (b : FiveTwo e V) : V.card=7 := by
  have h := width_sum V e
  rw [b.1,b.2] at h
  exact h.symm

theorem lift_rank (hq : IsPrimitiveRoot q 14)
    {U V : Side} {r e : Bool} (x : FourThree r U) (m : FiveTwo e V) (P : Prop) [Decidable P]
    (test : Signed (-q) (keys U r) (keys U (!r)) (keys V e) (keys V (!e)) ↔ P) :
    actual q (U,V)=if P then 6 else 7 := by
  have eq : actual q (U,V)<7 ↔ P := by
    rw [← card_43 x,oriented hq r e]
    exact test
  have lo := paired_bound hq U V r e
  change min (width U r) (width V e)+min (width U (!r)) (width V (!e)) ≤
    actual q (U,V) at lo
  rw [x.1,x.2,m.1,m.2] at lo
  have hi : actual q (U,V) ≤ U.card := by
    simpa [actual] using Matrix.rank_le_card_height (physical q U V)
  rw [card_43 x] at hi
  split_ifs with d
  · have drop := eq.mpr d
    omega
  · have nd : ¬ actual q (U,V)<7 := fun h => d (eq.mp h)
    omega

end RF.T41.Fourteen.Rows.Seven
