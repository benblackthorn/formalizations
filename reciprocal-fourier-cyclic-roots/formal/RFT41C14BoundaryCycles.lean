module

public import RFT41C14BoundaryCorrection

public section

/- The two ratios fail for different original labels: a short
   output at the omitted key versus a long input at the double key. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

attribute [local instance] RF.T41.Fourteen.primeSeven

private theorem wrap {x y : K} (a : K) (eq : x = y+7*a) : x = y := by
  rw [eq,show (7:K) = 0 by decide,zero_mul,add_zero]

theorem ratio_two (hq : IsPrimitiveRoot q 14) (p a : K) (ha : a ≠ 0) (C : ℂ)
    (A B : Slice) (read : ∀ t, B t = C * fan q p (2*a) t)
    (law : ∀ t, t ≠ 1 → -A t = (stripe {2,4} t:ℂ)*B t)
    (van : momentAt q (-(p+a)) A = 0) : A 1 - B 1 = 0 := by
  let k := -(p+a)
  have up : k+(p+2*a) ≠ 0 := by rw [show k+(p+2*a) = a by unfold k; ring]; exact ha
  have down : k+(p-2*a) ≠ 0 := by
    rw [show k+(p-2*a) = (-3)*a by unfold k; ring]
    exact mul_ne_zero (by decide) ha
  have v : momentAt q k (-A) = 0 := by
    unfold momentAt at van ⊢
    simpa [k,Finset.sum_neg_distrib] using congrArg Neg.neg van
  have eq : B = fun t => C * fan q p (2*a) (t-0) := funext fun t => by
    simpa using read t
  have f : momentAt q k B = 0 := by rw [eq]; exact fan_total hq k p (2*a) 0 C up down
  have z : ψ q (k*1)*B 1 + (∑ t ∈ ({2,4}:Layer), ψ q (k*t)*B t) = 0 := by
    rw [eq]
    refine three_cycle hq k p (2*a) 0 1 2 4 C (by decide) ?_ ?_ ?_
    · apply wrap a; unfold powerIndex k; ring
    · apply wrap (2*a); unfold powerIndex k; ring
    · apply wrap a; unfold powerIndex k; ring
  have q₁ := correction hq k 1 {2,4} B (-A) (by decide) law v f z
  change -A 1 + B 1 = 0 at q₁
  calc
    _ = -(-A 1 + B 1) := by ring
    _ = 0 := by rw [q₁,neg_zero]

theorem ratio_three (hq : IsPrimitiveRoot q 14) (p a : K) (ha : a ≠ 0) (C : ℂ)
    (F G : Slice) (read : ∀ t, F t = C * fan q (-p) a (t-1))
    (law : ∀ t, t ≠ 0 → G t = (stripe {6,4} t:ℂ)*F t)
    (van : momentAt q (p+3*a) G = 0) : F 0 + G 0 = 0 := by
  let k := p+3*a
  have up : k+(-p+a) ≠ 0 := by
    rw [show k+(-p+a) = 4*a by unfold k; ring]
    exact mul_ne_zero (by decide) ha
  have down : k+(-p-a) ≠ 0 := by
    rw [show k+(-p-a) = 2*a by unfold k; ring]
    exact mul_ne_zero (by decide) ha
  have f : momentAt q k F = 0 := by rw [funext read]; exact fan_total hq k (-p) a 1 C up down
  have z : ψ q (k*0)*F 0 + (∑ t ∈ ({6,4}:Layer), ψ q (k*t)*F t) = 0 := by
    rw [funext read]
    refine three_cycle hq k (-p) a 1 0 6 4 C (by decide) ?_ ?_ ?_
    · apply wrap (-2*a); unfold powerIndex k; ring
    · apply wrap (2*a); unfold powerIndex k; ring
    · apply wrap (2*a); unfold powerIndex k; ring
  rw [add_comm]
  exact correction hq k 0 {6,4} F G (by decide) law van f z

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
