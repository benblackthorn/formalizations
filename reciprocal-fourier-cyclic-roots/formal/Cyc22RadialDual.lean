module

public import Cyc22RadialDirection

public section

open scoped BigOperators

/- Write U(f) = −J F f / 22. All identities are bilinear over ℂ,
   on the same positive transform. There is no conjugation. -/
namespace Cyc22.LengthInterface.Boundary.Flux

variable {q : ℂ} {A V : Finset G} {h w : Vec}

private theorem wave_inj (hq : IsPrimitiveRoot q 22) : Function.Injective (wave q) := by
  intro a b hab
  have e : weightLine q a = weightLine q b := by
    funext i
    unfold weightLine
    rw [hab]
  funext i
  have f := congrArg (fun x => wave q x i) e
  change wave q (weightLine q a) i = wave q (weightLine q b) i at f
  rw [read_weight hq,read_weight hq] at f
  simpa using f

theorem reverse_weight (hq : IsPrimitiveRoot q 22) (w : Vec) (i : G) :
    wave q (wave q w) (-i) / 22 = w i := by
  have e : weightLine q (wave q w) = (fun k => -w k) := by
    apply wave_inj hq
    funext j
    have p : ∀ k, (-1 : ℂ) * w k = -w k := fun _ => neg_one_mul _
    rw [read_weight hq,← wave_scale q (-1) p j,neg_one_mul]
  have f := congrFun e i
  change -(wave q (wave q w) (-i)) / 22 = -w i at f
  rw [neg_div] at f
  simpa using f

end Cyc22.LengthInterface.Boundary.Flux
