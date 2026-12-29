module

public import RFT41C14SevenShortCount

public section

/- A target dyad N is transported about its actual midpoint, not about zero in the raw key
labels. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

variable {a b y z : I}
attribute [local instance] RF.T41.Fourteen.primeSeven

/-- Dilation factor two or four selected by a bit. -/
@[expose] def dial (l : Bool) : I := if l then 2 else 4
/-- Dilate a residue about four times the sum of the selected residues. -/
@[expose] def spreadKey (l : Bool) (N : Finset I) (i : I) : I :=
  let c := 4*total N
  c+dial l*(i-c)
/-- Image of the residue set under the selected centred dilation. -/
@[expose] def spread (l : Bool) (N : Finset I) : Finset I :=
  Finset.univ.filter (fun i => ∃ j ∈ N, i=spreadKey l N j)

theorem spread_pair (l : Bool) (short : N={y,z}) :
    spread l N={spreadKey l N z,spreadKey l N y} := by
  ext i
  rw [spread,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨j,mem,eq⟩
    rw [short,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact .inr eq
    · exact .inl eq
  · rintro (h|h)
    · exact ⟨z,by rw [short]; simp,h⟩
    · exact ⟨y,by rw [short]; simp,h⟩

theorem spread_data (l : Bool) (yz : y≠z) (short : N={y,z}) :
    spreadKey l N z + spreadKey l N y=y+z ∧
    spreadKey l N y - spreadKey l N z=dial l*(y-z) := by
  have mid : 2*(4*total N)=y+z := by
    rw [← mul_assoc,show (2:I)*4=1 by decide,one_mul,pair_total yz short]
  dsimp only [spreadKey]
  constructor
  · linear_combination (1-dial l)*mid
  · ring

theorem dial_rule (l : Bool) (A B : I) :
    (if l then Twice A B else Twice B A) ↔
    A=dial l*B ∨ A= -(dial l*B) := by
  cases l
  · change Twice B A ↔ A=4*B ∨ A= -(4*B)
    have inv (x : I) : 4*(2*x)=x := by rw [← mul_assoc,show (4:I)*2=1 by decide,one_mul]
    have inv' (x : I) : 2*(4*x)=x := by rw [← mul_assoc,show (2:I)*4=1 by decide,one_mul]
    constructor
    · rintro (e|e)
      · exact .inl (by rw [e,inv])
      · exact .inr (by rw [e,mul_neg,inv,neg_neg])
    · rintro (e|e)
      · exact .inl (by rw [e,inv'])
      · exact .inr (by rw [e,mul_neg,inv',neg_neg])
  · rfl

theorem spread_clear (l : Bool) (yz : y≠z) (s : a+b=y+z) (d : b-a=dial l*(y-z)) :
    a≠b ∧ Clear a b y z := by
  have nz : b-a≠0 := by
    rw [d]
    exact mul_ne_zero (by cases l <;> decide) (sub_ne_zero.mpr yz)
  have n : b-a≠y-z := by
    intro eq
    have bad : dial l=1 := mul_right_cancel₀ (sub_ne_zero.mpr yz)
      (by linear_combination eq-d)
    exact (by cases l <;> decide : dial l≠1) bad
  have p : b-a≠ -(y-z) := by
    intro eq
    have bad : dial l= -1 := mul_right_cancel₀ (sub_ne_zero.mpr yz)
      (by linear_combination eq-d)
    exact (by cases l <;> decide : dial l≠ -1) bad
  refine ⟨(sub_ne_zero.mp nz).symm,?_,?_,?_,?_⟩
  · intro e; apply p; linear_combination s+2*e
  · intro e; apply n; linear_combination -s-2*e
  · intro e; apply n; linear_combination s+2*e
  · intro e; apply p; linear_combination -s-2*e

private theorem ordered_pair {p q : I} (s : a+b=p+q) (d : b-a=q-p) :
    ({a,b}:Finset I)={p,q} := by
  have t : (2:I)≠0 := by decide
  have x : a=p := mul_left_cancel₀ t (by linear_combination s-d)
  have y : b=q := mul_left_cancel₀ t (by linear_combination s+d)
  rw [x,y]

theorem spread_forced (l : Bool) (yz : y≠z) (short : N={y,z})
    (s : a+b=y+z) (rule : if l then Twice (b-a) (y-z) else Twice (y-z) (b-a)) :
    ({a,b}:Finset I)=spread l N := by
  obtain ⟨h,k⟩ := spread_data l yz short
  rw [spread_pair l short]
  rcases (dial_rule l _ _).mp rule with e|e
  · exact ordered_pair (s.trans h.symm) (e.trans k.symm)
  · have pair : ({a,b}:Finset I)={b,a} := by
      ext i
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    rw [pair]
    exact ordered_pair (by linear_combination s-h) (by linear_combination -e-k)

end RF.T41.Fourteen.Rows.Seven
