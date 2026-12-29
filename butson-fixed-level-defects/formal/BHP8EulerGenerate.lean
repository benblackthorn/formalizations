module

public import BHP8EulerPlane

public section

/- The two complete perpendicular rotation circles suffice. This
   theorem needs neither a Lie algebra nor a connectedness premise. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles

theorem reach (x : Point) (hx : dot x x = 1) :
    ∃ a b c d : ℝ, a^2+b^2=1 ∧ c^2+d^2=1 ∧ E a b (F c d e) = x := by
  rcases x with ⟨x,y,z⟩
  let t := Real.sqrt (y^2+z^2)
  have ht : t^2 = y^2+z^2 := Real.sq_sqrt (add_nonneg (sq_nonneg y) (sq_nonneg z))
  have norm : x^2+(-t)^2 = 1 := by
    rw [neg_sq,ht]
    simp only [dot] at hx
    calc
      _ = x*x+y*y+z*z := by ring
      _ = _ := hx
  by_cases h : t=0
  · have both : y^2+z^2 = 0 := by rw [← ht,h]; norm_num
    have y0 : y^2=0 := le_antisymm (by
      calc
        _ ≤ y^2+z^2 := le_add_of_nonneg_right (sq_nonneg z)
        _ = 0 := both) (sq_nonneg y)
    have z0 : z^2=0 := le_antisymm (by
      calc
        _ ≤ y^2+z^2 := le_add_of_nonneg_left (sq_nonneg y)
        _ = 0 := both) (sq_nonneg z)
    have hy : y=0 := (mul_eq_zero.mp ((pow_two y).symm.trans y0)).elim id id
    have hz : z=0 := (mul_eq_zero.mp ((pow_two z).symm.trans z0)).elim id id
    refine ⟨1,0,x,-t,by norm_num,norm,?_⟩
    simp [E,F,e,h,hy,hz]
  · refine ⟨z/t,-(y/t),x,-t,?_,norm,?_⟩
    · rw [neg_sq,div_pow,div_pow,← add_div,add_comm (z^2),← ht,div_self (pow_ne_zero 2 h)]
    · simp only [E,F,e,mul_one,mul_zero,add_zero,zero_add,zero_sub,
        neg_mul,neg_neg,div_mul_cancel₀ _ h]

theorem stabilizer {G : Point → Point} (p : ProperMove G) (h : G e=e) :
    ∃ a b : ℝ, a^2+b^2=1 ∧ G=E a b := by
  have first (x : Point) : (G x).1 = x.1 := by
    have s := p.metric e x
    rw [h] at s
    simpa only [dot,e,one_mul,zero_mul,add_zero] using s
  let a := (G f).2.1
  let b := (G f).2.2
  have hf : (G f).1=0 := first f
  have norm : a^2+b^2=1 := by
    have z := (p.metric f f).trans (show dot f f = 1 by norm_num [dot,f])
    rw [dot,hf,zero_mul,zero_add] at z
    simpa only [a,b,pow_two] using z
  refine ⟨a,b,norm,?_⟩
  funext x
  have y : a*(G x).2.1+b*(G x).2.2 = x.2.1 := by
    have z := (p.metric f x).trans (show dot f x = x.2.1 by simp [dot,f])
    rw [dot,hf,zero_mul,zero_add] at z
    exact z
  have z : a*(G x).2.2-b*(G x).2.1 = x.2.2 := by
    have w := (p.orientation e f x).trans (show volume e f x = x.2.2 by simp [volume,e,f])
    rw [h] at w
    simpa only [volume,e,one_mul,zero_mul,add_zero] using w
  refine Prod.ext (first x) (Prod.ext ?_ ?_)
  · calc
      _ = (a^2+b^2)*(G x).2.1 := by rw [norm,one_mul]
      _ = a*(a*(G x).2.1+b*(G x).2.2) - b*(a*(G x).2.2-b*(G x).2.1) := by ring
      _ = _ := by rw [y,z]; rfl
  · calc
      _ = (a^2+b^2)*(G x).2.2 := by rw [norm,one_mul]
      _ = b*(a*(G x).2.1+b*(G x).2.2) + a*(a*(G x).2.2-b*(G x).2.1) := by ring
      _ = _ := by rw [y,z]; rfl

theorem euler {G : Point → Point} (h : ProperMove G) :
    ∃ a b c d u v : ℝ, a^2+b^2=1 ∧ c^2+d^2=1 ∧ u^2+v^2=1 ∧
      G = E a b ∘ (F c d ∘ E u v) := by
  have unit := (h.metric e e).trans (show dot e e=1 by norm_num [dot,e])
  obtain ⟨a,b,c,d,s,t,hit⟩ := reach (G e) unit
  let J := F c (-d) ∘ (E a (-b) ∘ G)
  have good : ProperMove J := (properF (negUnit t)).comp ((properE (negUnit s)).comp h)
  have fixed : J e = e := by
    change F c (-d) (E a (-b) (G e)) = e
    rw [← hit,undoE s,undoF t]
  obtain ⟨u,v,n,w⟩ := stabilizer good fixed
  refine ⟨a,b,c,d,u,v,s,t,n,?_⟩
  rw [← w]
  funext x
  change G x = E a b (F c d (F c (-d) (E a (-b) (G x))))
  rw [restoreF t,restoreE s]

end Butson.EightMoment.Rotation.Circles
