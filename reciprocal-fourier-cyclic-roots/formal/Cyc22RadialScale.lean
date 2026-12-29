module

public import Cyc22RadialValue

public section

open scoped BigOperators

/- h' = δ h and w' = α w are independent normalizations.
   Pass from a direction for h' to one for h by multiplying by δ. -/
namespace Cyc22.LengthInterface.Boundary.Flux

variable {q : ℂ} {A V : Finset G} {h w h' w' b : Vec} {δ α : ℂ}

theorem weight_scale (q : ℂ) (dh : ∀ i, δ * h i = h' i) (j : G) :
    δ * weightLine q h j = weightLine q h' j := by
  unfold weightLine
  rw [← wave_scale q δ dh (-j)]
  ring

theorem rescale (dh : ∀ i, δ * h i = h' i) (db : Direction q A V h' b) :
    Direction q A V h (fun i => δ * b i) := by
  constructor
  · intro i hi
    rw [← mul_assoc,mul_comm (h i) δ,dh i,db.1 i hi]
  intro j hj
  have eb : ∀ i, δ * b i = (fun i => δ * b i) i := fun _ => rfl
  rw [← wave_scale q δ eb j,← mul_assoc,mul_comm (weightLine q h j) δ,
    weight_scale q dh j,db.2 j hj]

private theorem scaled_sum {S : Finset G} {x y a b : Vec} (nz : α ≠ 0)
    (e : ∀ i, δ * b i = a i) (f : ∀ i, α * x i = y i)
    (hx : ∀ i ∈ S, x i ≠ 0) :
    (∑ i ∈ S, a i / x i) = (δ * α) * (∑ i ∈ S, b i / y i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [← e i,← f i]
  apply (div_eq_iff (hx i hi)).mpr
  have cancel : b i = b i / (α * x i) * (α * x i) :=
    (div_eq_iff (mul_ne_zero nz (hx i hi))).mp rfl
  calc
    _ = δ * (b i / (α * x i) * (α * x i)) := congrArg (δ * ·) cancel
    _ = _ := by ring

theorem scaled_value (hq : IsPrimitiveRoot q 22) (s : Lines q A V h w)
    (nz : α ≠ 0) (aw : ∀ i, α * w i = w' i) (δ : ℂ) (b : Vec) :
    value q A V w (fun i => δ * b i) = (δ * α) * value q A V w' b := by
  have eb : ∀ i, δ * b i = (fun i => δ * b i) i := fun _ => rfl
  have u := units hq s
  have x := wave_scale q α aw
  have t := scaled_sum nz eb x u.2.2.1
  have f := scaled_sum nz (wave_scale q δ eb) (wave_scale q α x) u.2.2.2
  unfold value
  rw [t,f]
  ring

end Cyc22.LengthInterface.Boundary.Flux
