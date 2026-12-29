module

public import RFT41C14SixPlane

public section

/- The u=v=0 obstruction for literal signed rows. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity

variable {q ψ : ℂ} {X Y M N P : Finset I}

theorem single_hole (p6 : P.card = 6) :
    ∃ h : I, Pᶜ = {h} ∧ ∀ x, x ∈ P ↔ x ≠ h := by
  have hc : (Pᶜ).card = 1 := by
    rw [Finset.card_compl,p6]
    change Fintype.card (ZMod 7) - 6 = 1
    rw [ZMod.card]
  obtain ⟨h,e⟩ := Finset.card_eq_one.mp hc
  refine ⟨h,e,?_⟩
  intro x
  have a : x ∉ P ↔ x=h := by rw [← Finset.mem_compl,e,Finset.mem_singleton]
  simpa only [not_not] using not_congr a

theorem block00 (hp : IsPrimitiveRoot ψ 7) {h i j k : I}
    (hole : ∀ x, x ∈ P ↔ x ≠ h) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (Y : Finset I) :
    shot ψ P Y (atom ψ h i k) i * shot ψ P Y (atom ψ h j k) j -
    shot ψ P Y (atom ψ h j k) i * shot ψ P Y (atom ψ h i k) j ≠ 0 := by
  simp only [shot,spike hp hole,ite_true,ite_eq_right ij,ite_eq_right ij.symm,
    ite_eq_right ik,ite_eq_right jk,sub_zero]
  exact odd_block hp (h*i) (h*j)
    (order_transform hp Y (order_atom hp h i k) i)
    (order_transform hp Y (order_atom hp h j k) j)
    (order_transform hp Y (order_atom hp h j k) i)
    (order_transform hp Y (order_atom hp h i k) j)

theorem zero_zero (hq : IsPrimitiveRoot q 14)
    (six : X.card + Y.card = 6) (m4 : M.card=4) (n2 : N.card=2)
    (src : Disjoint X Y) (tgt : Disjoint M N) : ¬ Signed (-q) X Y M N := by
  intro sol
  obtain ⟨F,live,long,short⟩ := no_overlap src sol
  have p6 : (X ∪ Y).card = 6 := (Finset.card_union_of_disjoint src).trans six
  have t6 : (M ∪ N).card = 6 := by rw [Finset.card_union_of_disjoint tgt,m4,n2]
  obtain ⟨h,_,hole⟩ := single_hole p6
  obtain ⟨k,_,missing⟩ := single_hole t6
  obtain ⟨i,j,ij,pair⟩ := Finset.card_eq_two.mp n2
  have ni : i ∈ N := by simp [pair]
  have nj : j ∈ N := by simp [pair]
  have oi : i ∉ M := fun a => Finset.disjoint_left.mp tgt a ni
  have oj : j ∉ M := fun a => Finset.disjoint_left.mp tgt a nj
  have ik := (missing i).mp (Finset.mem_union.mpr (.inr ni))
  have jk := (missing j).mp (Finset.mem_union.mpr (.inr nj))
  have ok : k ∉ M := fun a =>
    (missing k).mp (Finset.mem_union.mpr (.inl a)) rfl
  obtain ⟨α,β,eq⟩ := plane (M := M) (N := N) hq hole (by rw [p6,t6]) pair ij ik jk oi oj ok long
  have inc : Y ⊆ X ∪ Y := fun _ a => Finset.mem_union.mpr (.inr a)
  exact plane_killed eq inc live (short i ni) (short j nj)
    (block00 (seven_root hq) hole ij ik jk Y)

/-- Works for arbitrary splitting of the six distinct input keys. -/
theorem literal00 (hq : IsPrimitiveRoot q 14) {U V : Side} (r e : Bool)
    (six : (keys U r).card + (keys U (!r)).card = 6)
    (m4 : (keys V e).card = 4) (n2 : (keys V (!e)).card = 2)
    (src : Disjoint (keys U r) (keys U (!r)))
    (tgt : Disjoint (keys V e) (keys V (!e))) :
    ¬ actual q (U,V) < U.card := by
  rw [oriented hq r e]
  exact zero_zero hq six m4 n2 src tgt

end RF.T41.Fourteen.Rows.Six
