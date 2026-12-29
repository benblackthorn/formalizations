module

public import Cyc22RectExtinguish

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

variable {X Y M N : Finset Key} {u v : Key → ℂ} {q : ℂ}

/-- Extension by zero outside the selected subset. -/
@[expose] noncomputable def pad (S : Finset Key) (w : Key → ℂ) (x : Key) : ℂ :=
  if x ∈ S then w x else 0

theorem wider (q : ℂ) {S T : Finset Key} (sub : S ⊆ T)
    (w : Key → ℂ) (t : Key) : packet q T (pad S w) t=packet q S w t := by
  have e : packet q S (pad S w) t=packet q T (pad S w) t := by
    unfold packet
    apply Finset.sum_subset sub
    intro x _ hx
    rw [pad,ite_eq_right hx,zero_mul]
  rw [← e]
  unfold packet
  apply Finset.sum_congr rfl
  intro x hx
  rw [pad,ite_eq_left hx]

/-- Sum of the two zero-extended input functions. -/
@[expose] noncomputable def merged (X Y : Finset Key) (u v : Key → ℂ) (x : Key) :=
  pad X u x + pad Y v x

theorem combine (q : ℂ) (X Y : Finset Key) (u v : Key → ℂ) (t : Key) :
    packet q (X ∪ Y) (merged X Y u v) t=packet q X u t+packet q Y v t := by
  have a : X ⊆ X ∪ Y := fun _ h => Finset.mem_union.mpr (.inl h)
  have b : Y ⊆ X ∪ Y := fun _ h => Finset.mem_union.mpr (.inr h)
  rw [← wider q a u t,← wider q b v t]
  simp only [packet,merged,add_mul,Finset.sum_add_distrib]

theorem extinguish_union (hq : IsPrimitiveRoot q 22) (law : ThreeLaw q X Y M N u v)
    (cover : (X ∪ Y).card≤M.card) : ∀ x ∈ X ∪ Y, merged X Y u v x=0 := by
  apply extinguish hq cover
  intro t ht
  rw [combine,law.first ht]
  exact neg_add_cancel _

theorem compressed (law : ThreeLaw q X Y M N u v)
    (off : ∀ x ∈ X ∪ Y, merged X Y u v x=0) (t : Key) (ht : t ∈ N) :
    packet q (X ∩ Y) v t=0 := by
  have a : X ∩ Y ⊆ Y := fun _ h => (Finset.mem_inter.mp h).2
  have e : packet q (X ∩ Y) v t=packet q Y v t := by
    unfold packet
    apply Finset.sum_subset a
    intro y hy no
    have hx : y ∉ X := fun h => no (Finset.mem_inter.mpr ⟨h,hy⟩)
    have d := off y (Finset.mem_union.mpr (.inr hy))
    simp only [merged,pad,ite_eq_right hx,ite_eq_left hy,zero_add] at d
    rw [d,zero_mul]
  have z := no_wave q off t
  rw [combine,law.second ht] at z
  have twice : (2:ℂ)*packet q Y v t=0 :=
    calc
      _ = packet q Y v t + packet q Y v t := by ring
      _ = 0 := z
  exact e.trans ((mul_eq_zero.mp twice).resolve_left (by norm_num))

end Cyc22.Rect
