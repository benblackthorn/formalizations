module

public import RFT41C14SixSpikes

public section

/- Two short markers on distinct omitted keys. Recover the entire long plane by interpolation on
actual labels. -/
open RF.T41.Fourteen.Rows.Four renaming wave_ne → wave_live

noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity

variable {q ψ : ℂ} {X Y M N P : Finset I} {h i j k : I}

theorem sum_combination {F A B : I → ℂ} {α β : ℂ}
    (eq : ∀ x ∈ P, F x = α*A x + β*B x) (ψ : ℂ) (t : I) :
    rowSum ψ P F t = α*rowSum ψ P A t + β*rowSum ψ P B t := by
  unfold rowSum
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [eq x hx]
  ring

theorem shot_combination {F A B : I → ℂ} {α β : ℂ}
    (eq : ∀ x ∈ P, F x = α*A x + β*B x) (inc : Y ⊆ P) (ψ : ℂ) (t : I) :
    shot ψ P Y F t = α*shot ψ P Y A t + β*shot ψ P Y B t := by
  have eq' : ∀ x ∈ Y, F x = α*A x + β*B x := fun x hx => eq x (inc hx)
  rw [shot,sum_combination eq,sum_combination eq',shot,shot]
  ring

/-- This is a genuine spanning statement, not a supposition that
    arbitrary signed relations come from an externally supplied pair. -/
theorem plane (hq : IsPrimitiveRoot q 14)
    (hole : ∀ x, x ∈ P ↔ x ≠ h)
    (room : P.card ≤ (M ∪ N).card) (pair : N={i,j})
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (oi : i ∉ M) (oj : j ∉ M) (ok : k ∉ M)
    {F : I → ℂ} (long : ∀ t ∈ M, rowSum (-q) P F t=0) :
    ∃ α β : ℂ, ∀ x ∈ P,
      F x = α*atom (-q) h i k x + β*atom (-q) h j k x := by
  have hp := seven_root hq
  let A := atom (-q) h i k
  let B := atom (-q) h j k
  let α := rowSum (-q) P F i / (7*wave (-q) (h*i))
  let β := rowSum (-q) P F j / (7*wave (-q) (h*j))
  have solve (u : I) : rowSum (-q) P F u /
      (7*wave (-q) (h*u)) * (7*wave (-q) (h*u)) = rowSum (-q) P F u :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (wave_live hp _))
  let G := fun x => α*A x + β*B x
  have same (t : I) (ht : t ∈ M ∪ N) :
      rowSum (-q) P G t = rowSum (-q) P F t := by
    have eq : ∀ x ∈ P, G x = α*A x + β*B x := fun _ _ => rfl
    rw [sum_combination eq]
    unfold A B
    rw [spike hp hole,spike hp hole]
    rcases Finset.mem_union.mp ht with m | n
    · have ti : t ≠ i := fun e => oi (e ▸ m)
      have tj : t ≠ j := fun e => oj (e ▸ m)
      have tk : t ≠ k := fun e => ok (e ▸ m)
      simp only [ite_eq_right ti,ite_eq_right tj,ite_eq_right tk,
        long t m,sub_self,mul_zero,add_zero]
    · rw [pair,Finset.mem_insert,Finset.mem_singleton] at n
      rcases n with e|e
      · subst t
        simpa only [ite_true,ite_eq_right ij,ite_eq_right ik,sub_zero,mul_zero,add_zero,α]
          using solve i
      · subst t
        simpa only [ite_true,ite_eq_right ij.symm,ite_eq_right jk,
          sub_zero,mul_zero,zero_add,β]
          using solve j
  have eq : ∀ t ∈ M ∪ N, rowSum (-q) P (fun x => F x - G x) t = 0 := by
    intro t ht
    have e := same t ht
    simp only [rowSum,sub_mul,Finset.sum_sub_distrib] at e ⊢
    exact sub_eq_zero.mpr e.symm
  refine ⟨α,β,?_⟩
  intro x hx
  exact sub_eq_zero.mp (prime_force hq room _ eq x hx)

theorem plane_killed {F A B : I → ℂ} {α β : ℂ}
    (eq : ∀ x ∈ P, F x = α*A x + β*B x) (inc : Y ⊆ P)
    (live : ∃ x ∈ P, F x ≠ 0)
    (fi : shot ψ P Y F i = 0) (fj : shot ψ P Y F j = 0)
    (det : shot ψ P Y A i * shot ψ P Y B j -
      shot ψ P Y B i * shot ψ P Y A j ≠ 0) : False := by
  rw [shot_combination eq inc] at fi fj
  have za : α=0 := by
    apply mul_right_cancel₀ det
    rw [zero_mul]
    linear_combination (shot ψ P Y B j)*fi - (shot ψ P Y B i)*fj
  have zb : β=0 := by
    apply mul_right_cancel₀ det
    rw [zero_mul]
    linear_combination (shot ψ P Y A i)*fj - (shot ψ P Y A j)*fi
  obtain ⟨x,hx,nz⟩ := live
  exact nz (by rw [eq x hx,za,zb]; ring)

end RF.T41.Fourteen.Rows.Six
