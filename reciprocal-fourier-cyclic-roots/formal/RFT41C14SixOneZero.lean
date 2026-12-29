module

public import RFT41C14SixCenters

public section

/- Recover the entire cofactor address from actual labels. No arbitrary matrix, supplied atlas
or historical rank is an input. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity

variable {q : ℂ} {X Y M N P : Finset I}

theorem address10 (p5 : P.card=5) (m4 : M.card=4) (n2 : N.card=2)
    (apart : Disjoint M N) :
    ∃ a b i j k : I, N={i,j} ∧ (M ∪ N)ᶜ={k} ∧ Five.Frame P M a b i j k := by
  have c : (Pᶜ).card=2 := by
    rw [Finset.card_compl,p5]
    change Fintype.card (ZMod 7) - 5 = 2
    rw [ZMod.card]
  obtain ⟨a,b,ab,holes⟩ := Finset.card_eq_two.mp c
  obtain ⟨i,j,ij,pair⟩ := Finset.card_eq_two.mp n2
  have u6 : (M ∪ N).card=6 := by rw [Finset.card_union_of_disjoint apart,m4,n2]
  obtain ⟨k,last,key⟩ := single_hole u6
  have ik := (key i).mp (Finset.mem_union.mpr (.inr (by simp [pair])))
  have jk := (key j).mp (Finset.mem_union.mpr (.inr (by simp [pair])))
  have eq : Mᶜ = N ∪ (M ∪ N)ᶜ := by
    ext x
    rw [Finset.mem_compl,Finset.mem_union,Finset.mem_compl,Finset.mem_union]
    constructor
    · intro out
      by_cases n : x ∈ N
      · exact .inl n
      · exact .inr (fun v => v.elim out n)
    · rintro (n|no) m
      · exact Finset.disjoint_left.mp apart m n
      · exact no (.inl m)
  refine ⟨a,b,i,j,k,pair,last,ab,ij,ik,jk,holes,?_⟩
  rw [eq,last,pair]
  ext x
  simp

/-- Centred holes and frequencies with equal marked generator values. -/
@[expose] def Aligned (ψ : ℂ) (X Y M N : Finset I) : Prop :=
  ∃ h a b i j k : I, X ∩ Y={h} ∧ N={i,j} ∧ (M ∪ N)ᶜ={k} ∧
    Five.Frame (X ∪ Y) M a b i j k ∧ a+b=2*h ∧ i+j=2*k ∧
    marked ψ Y h (Five.gen ψ a b k i j k) i =
    marked ψ Y h (Five.gen ψ a b k i j k) j

theorem one_zero (hq : IsPrimitiveRoot q 14) (six : X.card+Y.card=6)
    (u1 : (X ∩ Y).card=1) (m4 : M.card=4) (n2 : N.card=2)
    (apart : Disjoint M N) :
    Signed (-q) X Y M N ↔ Aligned (-q) X Y M N := by
  have p5 := single_union six u1
  have dim : (X ∪ Y).card=M.card+1 := by rw [p5,m4]
  constructor
  · intro sol
    obtain ⟨h,both⟩ := Finset.card_eq_one.mp u1
    obtain ⟨a,b,i,j,k,pair,last,fr⟩ := address10 p5 m4 n2 apart
    refine ⟨h,a,b,i,j,k,both,pair,last,fr,?_⟩
    rw [pair] at sol
    exact (two_missing hq both dim fr).mp sol
  · rintro ⟨h,a,b,i,j,k,both,pair,_,fr,proof⟩
    rw [pair]
    exact (two_missing hq both dim fr).mpr proof

/-- The scalar is kept in the iff: center alignment alone is not
    asserted to give an original relation. -/
theorem literal10 (hq : IsPrimitiveRoot q 14) {U V : Side} (r e : Bool)
    (six : (keys U r).card + (keys U (!r)).card = 6)
    (u1 : (keys U r ∩ keys U (!r)).card = 1)
    (m4 : (keys V e).card = 4) (n2 : (keys V (!e)).card = 2)
    (apart : Disjoint (keys V e) (keys V (!e))) :
    actual q (U,V) < U.card ↔
      Aligned (-q) (keys U r) (keys U (!r)) (keys V e) (keys V (!e)) := by
  rw [oriented hq r e]
  exact one_zero hq six u1 m4 n2 apart

end RF.T41.Fourteen.Rows.Six
