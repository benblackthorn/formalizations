module

public import RFT41C14FiveGenerator
public import RFT41C14SixHinge

public section

/- One long line for one overlapping input. The same labelled wave and the same generator must
be used at both markers. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity

variable {q ψ : ℂ} {X Y M N P : Finset I} {h a b i j k : I}

theorem lever_iff (hq : IsPrimitiveRoot q 14)
    (both : X ∩ Y={h}) (anyN : N.Nonempty)
    (dim : (X ∪ Y).card = M.card+1) {F : I → ℂ}
    (live : ∃ x ∈ X ∪ Y, F x ≠ 0)
    (long : ∀ t ∈ M, rowSum (-q) (X ∪ Y) F t = 0) :
    Signed (-q) X Y M N ↔ Steady (-q) (X ∪ Y) Y N h F := by
  refine ⟨?_,shared_rebuild both live long⟩
  intro sol
  obtain ⟨G,alive,old,c,cc⟩ := shared_witness (seven_root hq) both anyN sol
  obtain ⟨x,hx,fx⟩ := live
  have ratio := Five.one_line hq dim old long hx
  have gx : G x ≠ 0 := by
    intro e
    obtain ⟨z,hz,nz⟩ := alive
    have bad := ratio z hz
    rw [e,mul_zero] at bad
    exact mul_ne_zero nz fx bad
  have shift {T : Finset I} (sub : T ⊆ X ∪ Y) (t : I) :
      rowSum (-q) T G t * F x = rowSum (-q) T F t * G x := by
    unfold rowSum
    rw [Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro y hy
    linear_combination (wave (-q) (y*t)) * (ratio y (sub hy))
  have same (t : I) :
      shot (-q) (X ∪ Y) Y G t * F x = shot (-q) (X ∪ Y) Y F t * G x := by
    have p := shift (T := X ∪ Y) (fun _ a => a) t
    have s := shift (T := Y) (fun _ a => Finset.mem_union.mpr (.inr a)) t
    unfold shot
    linear_combination p - 2*s
  refine ⟨c * F x / G x,?_⟩
  intro t ht
  apply mul_right_cancel₀ gx
  rw [← same,cc t ht]
  calc
    _ = (c * F x / G x * G x) * wave (-q) (h*t) := by rw [div_mul_cancel₀ _ gx]; ring
    _ = _ := by ring

/-- Partial transform multiplied by the inverse wave at the marked centre. -/
@[expose] def marked (ψ : ℂ) (P : Finset I) (h : I) (F : I → ℂ) (n : I) :=
  rowSum ψ P F n * wave ψ (-(h*n))

theorem mark_order (hp : IsPrimitiveRoot ψ 7) (P : Finset I) (h : I)
    {F : I → ℂ} (hf : ∀ x, InOrder ψ (F x)) (n : I) :
    InOrder ψ (marked ψ P h F n) :=
  (order_transform hp P hf n).mul (power_order ψ _) hp

theorem steady_pair (hp : IsPrimitiveRoot ψ 7) {F : I → ℂ}
    (steady : Steady ψ P Y N h F) (ni : i ∈ N) (nj : j ∈ N) :
    marked ψ P h F i - marked ψ P h F j =
      2*(marked ψ Y h F i - marked ψ Y h F j) := by
  obtain ⟨c,cc⟩ := steady
  have e (n : I) (hn : n ∈ N) :
      marked ψ P h F n - 2*marked ψ Y h F n = c := by
    unfold marked
    rw [← mul_assoc,← sub_mul,← shot,cc n hn,mul_assoc,wave_cancel hp,mul_one]
  linear_combination (e i ni) - (e j nj)

theorem steady_back (hp : IsPrimitiveRoot ψ 7) {F : I → ℂ}
    (eq : marked ψ P h F i - marked ψ P h F j =
      2*(marked ψ Y h F i - marked ψ Y h F j)) :
    Steady ψ P Y {i,j} h F := by
  let c := marked ψ P h F i - 2*marked ψ Y h F i
  refine ⟨c,?_⟩
  intro t ht
  have same : marked ψ P h F t - 2*marked ψ Y h F t = c := by
    rcases Finset.mem_insert.mp ht with e|e
    · exact congrArg (fun v => marked ψ P h F v - 2*marked ψ Y h F v) e
    · rw [Finset.mem_singleton.mp e]
      unfold c
      linear_combination -eq
  have inv : wave ψ (-(h*t)) * wave ψ (h*t) = 1 := by
    rw [mul_comm,wave_cancel hp]
  rw [shot,← same,marked,marked,← mul_assoc,← sub_mul,mul_assoc,inv,mul_one]

theorem lever_frame (hq : IsPrimitiveRoot q 14) (both : X ∩ Y={h})
    (anyN : N.Nonempty) (dim : (X ∪ Y).card = M.card+1)
    (fr : Five.Frame (X ∪ Y) M a b i j k) (w : I) :
    Signed (-q) X Y M N ↔ Steady (-q) (X ∪ Y) Y N h
      (Five.gen (-q) a b w i j k) :=
  lever_iff hq both anyN dim (Five.gen_live (seven_root hq) fr w)
    (Five.long_zero (seven_root hq) fr w)

end RF.T41.Fourteen.Rows.Six
