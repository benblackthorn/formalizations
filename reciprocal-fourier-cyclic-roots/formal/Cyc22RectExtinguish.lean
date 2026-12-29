module

public import Cyc22RectAligned
public import Cyc22RectKeyGeometry

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

variable {X Y M N : Finset Key} {u v : Key → ℂ} {q : ℂ}

theorem extinguish (hq : IsPrimitiveRoot q 22) (room : X.card≤M.card)
    (kill : ∀ t ∈ M, packet q X u t=0) : ∀ x ∈ X, u x=0 := by
  by_cases limit : X.card≤10
  · have line : ThreeLaw q X ∅ M ∅ u (fun _ => 0) := by
      intro b t ht
      cases b
      · change t ∈ M at ht
        rw [kill t ht]
        simp [trill,packet]
      · change t ∈ (∅:Finset Key) at ht
        exact (Finset.notMem_empty _ ht).elim
    exact (aligned_under hq line (by simp) room le_rfl limit).1
  · have cap := rect_cap11 M
    have all := rect_all_keys (S:=M) (by omega)
    intro x hx
    have e := inverse_at hq X u x
    rw [ite_eq_left hx] at e
    have z : u x*11=0 := by
      rw [← e]
      apply Finset.sum_eq_zero
      intro t ht
      rw [kill t (by rw [all]; exact ht),zero_mul]
    exact (mul_eq_zero.mp z).resolve_right (by norm_num)

theorem no_wave (q : ℂ) {S : Finset Key} {w : Key → ℂ}
    (k : ∀ x ∈ S, w x=0) (t : Key) : packet q S w t=0 := by
  unfold packet
  exact Finset.sum_eq_zero fun x hx => by rw [k x hx,zero_mul]

theorem both_tests (law : ThreeLaw q X Y M N u v) {t : Key} (ht : t ∈ M ∩ N) :
    packet q Y v t=0 := by
  obtain ⟨long,short⟩ := Finset.mem_inter.mp ht
  have same : packet q Y v t = -packet q Y v t :=
    (law.second short).symm.trans (law.first long)
  have z : (2:ℂ)*packet q Y v t=0 := by
    calc
      _ = packet q Y v t + packet q Y v t := by ring
      _ = -packet q Y v t + packet q Y v t := congrArg (fun z => z+packet q Y v t) same
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)

theorem shared_tests (hq : IsPrimitiveRoot q 22) (law : ThreeLaw q X Y M N u v)
    (cover : X.card≤(M ∪ N).card) (many : Y.card≤(M ∩ N).card) : dead X Y u v := by
  have off := extinguish hq many (fun _ t => both_tests law t)
  have test (t : Key) (ht : t ∈ M ∪ N) : packet q X u t=0 := by
    have z : packet q Y v t=0 := no_wave q off t
    rcases Finset.mem_union.mp ht with a|b
    · rw [law.first a,z,neg_zero]
    · rw [law.second b,z]
  exact ⟨extinguish hq cover test,off⟩

end Cyc22.Rect
