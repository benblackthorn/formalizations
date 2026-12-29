module

public import RFT41C14SixRank

public section

/- A common two-omission plane address. Physical target orientation is not quotiented by this
ordered description. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity

variable {X Y M N P : Finset I} {i j k h : I}

/-- Three distinct positions forming the complement of the selected set. -/
structure Gaps (M : Finset I) (i j k : I) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  gone : Mᶜ={i,j,k}

theorem Gaps.out (g : Gaps M i j k) : i ∉ M ∧ j ∉ M ∧ k ∉ M := by
  have a : i ∈ Mᶜ := by rw [g.gone]; simp
  have b : j ∈ Mᶜ := by rw [g.gone]; simp
  have c : k ∈ Mᶜ := by rw [g.gone]; simp
  exact ⟨Finset.mem_compl.mp a,Finset.mem_compl.mp b,Finset.mem_compl.mp c⟩

theorem Gaps.under (g : Gaps M i j k) (m4 : M.card=4) :
    (M ∪ ({i,j} : Finset I)).card=6 := by
  have dis : Disjoint M ({i,j} : Finset I) := by
    rw [Finset.disjoint_left]
    intro x hx ix
    rcases Finset.mem_insert.mp ix with e | e
    · exact g.out.1 (e ▸ hx)
    · exact g.out.2.1 (Finset.mem_singleton.mp e ▸ hx)
  have pair : ({i,j} : Finset I).card=2 := Finset.card_eq_two.mpr ⟨i,j,g.ij,rfl⟩
  rw [Finset.card_union_of_disjoint dis,m4,pair]

theorem other_gaps (m4 : M.card=4) (oi : i ∉ M) :
    ∃ j k, Gaps M i j k := by
  have mc : (Mᶜ).card=3 := by
    rw [Finset.card_compl,m4]
    change Fintype.card (ZMod 7)-4=3
    rw [ZMod.card]
  have mem := Finset.mem_compl.mpr oi
  have size : ((Mᶜ).erase i).card=2 := by
    rw [Finset.card_erase_of_mem mem,mc]
  obtain ⟨j,k,jk,pair⟩ := Finset.card_eq_two.mp size
  have ji := (Finset.mem_erase.mp (show j ∈ (Mᶜ).erase i by rw [pair]; simp)).1
  have ki := (Finset.mem_erase.mp (show k ∈ (Mᶜ).erase i by rw [pair]; simp)).1
  exact ⟨j,k,ji.symm,ki.symm,jk,by rw [← pair,Finset.insert_erase mem]⟩

theorem separated_hole (x3 : X.card=3) (y3 : Y.card=3) (sep : Disjoint X Y) :
    ∃ h : I, (X ∪ Y)ᶜ={h} := by
  have six : (X ∪ Y).card=6 := by rw [Finset.card_union_of_disjoint sep,x3,y3]
  obtain ⟨h,e,_⟩ := single_hole six
  exact ⟨h,e⟩

theorem apart_from (one : Pᶜ={h}) (x : I) : x ∈ P ↔ x ≠ h := by
  have a : x ∉ P ↔ x = h := by rw [← Finset.mem_compl,one,Finset.mem_singleton]
  simpa only [not_not] using not_congr a

theorem hole_away (one : (X ∪ Y)ᶜ={h}) : h ∉ Y :=
  fun a => (apart_from one h).mp (Finset.mem_union.mpr (.inr a)) rfl

theorem single_target (m4 : M.card=4) (n2 : N.card=2)
    (v1 : (M ∩ N).card=1) :
    ∃ i j k n : I, Gaps M i j k ∧ n ∈ M ∧ N={i,n} := by
  obtain ⟨n,e⟩ := Finset.card_eq_one.mp v1
  obtain ⟨mn,nn⟩ := at_joint e
  have size : (N.erase n).card=1 := by rw [Finset.card_erase_of_mem nn,n2]
  obtain ⟨i,er⟩ := Finset.card_eq_one.mp size
  obtain ⟨ne,ni⟩ := Finset.mem_erase.mp (show i ∈ N.erase n by rw [er]; simp)
  have om : i ∉ M := fun mi => ne (at_only e mi ni)
  obtain ⟨j,k,g⟩ := other_gaps m4 om
  refine ⟨i,j,k,n,g,mn,?_⟩
  have eq : N={n,i} := by rw [← er,Finset.insert_erase nn]
  rw [eq]
  ext x
  simp [or_comm]

end RF.T41.Fourteen.Rows.Six
