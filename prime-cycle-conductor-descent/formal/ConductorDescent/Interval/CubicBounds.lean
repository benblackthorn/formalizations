module

public import ConductorDescent.Interval.CubicPlan

/-!
# The moment equations have degree at most two

After linear substitution the singleton second moments are squares.
The other quadratic terms are products of two first moments, products
of a first moment with a carry, and squares of the carry.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Nine Lift

variable (p : Plan) (n : Spot → ℕ)

theorem deg_slot (k : Key) : Degree 1 (fun x => restrict n (p.plug x) k) := by
  unfold restrict
  by_cases h : active n k = true
  · simp only [h,↓reduceIte]
    exact Degree.linear _
  simp only [h]
  exact Degree.const _ _

theorem deg_expression (g : Form) : Degree 1 (fun x => expression n (p.plug x) g) := by
  apply Degree.sum g (fun k x =>
    if k.1 then -restrict n (p.plug x) k.2 else restrict n (p.plug x) k.2)
  rintro ⟨(_|_),k⟩
  · exact deg_slot p n k
  exact (deg_slot p n k).neg

private theorem deg_first (s : Spot) : Degree 1 (fun x => X n (p.plug x) s) :=
  deg_slot p n (some (false,s))

private theorem deg_second (s : Spot) : Degree 2 (fun x => Y n (p.plug x) s) := by
  by_cases e : n s = 1
  · simp only [Y,e,↓reduceIte,sq]
    exact (deg_first p n s).mul (deg_first p n s)
  simp only [Y,e,↓reduceIte]
  exact (deg_slot p n (some (true,s))).raise

private theorem deg_debt (s t : Spot) :
    Degree 1 (fun x => debt (p.plug x none) s.time t.time) := by
  by_cases h : s.time < t.time
  · simp only [debt,h,↓reduceIte]
    exact (Degree.linear _).neg
  simp only [debt,h,↓reduceIte]
  exact Degree.const _ _

private theorem deg_rectangle (s t : Spot) :
    Degree 2 (fun x => rectangle true (n s) (n t) (debt (p.plug x none) s.time t.time)
      (X n (p.plug x) s) (X n (p.plug x) t) (Y n (p.plug x) s) (Y n (p.plug x) t)) := by
  have d := deg_debt p s t
  have xs := deg_first p n s
  have xt := deg_first p n t
  have y := ((deg_second p n s).right (n t)).add ((deg_second p n t).scale (n s))
  have diff := (xs.right (n t)).sub (xt.scale (n s))
  simp only [rectangle,↓reduceIte,sq]
  exact ((y.add (xs.mul xt)).sub (d.mul diff)).add (((d.mul d).right _).right _)

theorem deg_equation (q : Query) : Degree 2 (fun x => equation n (p.plug x) true q) := by
  apply Degree.sum spots (fun s x => term n (p.plug x) true q s)
  intro s
  rcases q with ⟨b,t⟩ | ⟨r,up,c⟩
  · by_cases h : s.side = b ∧ s.time = t
    · simp only [term,h,↓reduceIte]
      exact deg_second p n s
    simp only [term,h,↓reduceIte]
    exact Degree.const _ _
  · by_cases h : (up && !s.upper) = true
    · simp only [term,h,↓reduceIte]
      exact Degree.const _ _
    simp only [term,h]
    exact deg_rectangle p n s (target s r up c)

end ConductorDescent.Interval.Cubic
