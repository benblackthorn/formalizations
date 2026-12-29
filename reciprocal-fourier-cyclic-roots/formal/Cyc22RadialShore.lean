module

public import Cyc22RadialReflect

public section

open scoped BigOperators

/- A column-side direction d = −JFa/22. Both equations then have
   right-hand side −1, and the two sums use actual Aᶜ,V labels. -/
noncomputable section
namespace Cyc22.LengthInterface.Boundary.Flux.Shore

/-- Reciprocal equations in terms of the transformed direction and the complementary sites. -/
@[expose] def Path (q : ℂ) (A V : Finset G) (h d : Vec) : Prop :=
  (∀ i ∈ A, h i * wave q d i = -1) ∧
  (∀ j ∈ Vᶜ, wave q h j * d j = -1)

/-- Difference of the row and column ratio sums along a path. -/
@[expose] def count (q : ℂ) (A V : Finset G) (w d : Vec) : ℂ :=
  (∑ i ∈ Aᶜ, wave q d i / wave q w i) - ∑ j ∈ V, d j / w j

/-- Direction reconstructed by negating the Fourier transform of the path vector. -/
@[expose] def restore (q : ℂ) (d : Vec) : Vec := fun i => -wave q d i

variable {q : ℂ} {A V : Finset G} {h w d a : Vec}

theorem backward (hq : IsPrimitiveRoot q 22) (d : Vec) :
    weightLine q (restore q d) = d := by
  have e : ∀ i, (-1 : ℂ) * wave q d i = restore q d i := fun _ => neg_one_mul _
  funext j
  rw [weightLine,← wave_scale q (-1) e,neg_one_mul,neg_neg,reverse_weight hq]

theorem path_iff (hq : IsPrimitiveRoot q 22) (h a : Vec) (A V : Finset G) :
    Direction q A V h a ↔ Path q A V h (weightLine q a) := by
  constructor
  · intro t
    constructor
    · intro i hi
      rw [read_weight hq,mul_neg,t.1 i hi]
    intro j hj
    have b : -j ∈ freqZeros V := by
      simpa only [freqZeros,Finset.mem_filter,Finset.mem_univ,true_and,neg_neg]
        using Finset.mem_compl.mp hj
    have f := t.2 (-j) b
    unfold weightLine at f ⊢
    rw [neg_neg] at f
    rw [← f]
    ring
  intro t
  constructor
  · intro i hi
    have f := t.1 i hi
    rw [read_weight hq,mul_neg] at f
    simpa using f
  intro j hj
  have b : -j ∈ Vᶜ := by
    simpa only [freqZeros,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl]
      using hj
  have f := t.2 (-j) b
  unfold weightLine at f ⊢
  rw [neg_neg] at f
  rw [← f]
  ring

theorem restore_path (hq : IsPrimitiveRoot q 22) (p : Path q A V h d) :
    Direction q A V h (restore q d) := by
  rw [path_iff hq,backward hq]
  exact p

private theorem reflected (hq : IsPrimitiveRoot q 22) (a : Vec) (j : G) (nz : w j ≠ 0) :
    wave q a (-j) / wave q (wave q w) (-j) = -(weightLine q a j / w j) := by
  have n : (22 : ℂ) ≠ 0 := by norm_num
  have e : -wave q a (-j) = weightLine q a j * 22 := (div_eq_iff n).mp rfl
  have f := (div_eq_iff n).mp (reverse_weight hq w j)
  have g : weightLine q a j = weightLine q a j / w j * w j := (div_eq_iff nz).mp rfl
  rw [f,div_eq_iff (mul_ne_zero nz n),neg_mul,← mul_assoc,← g,← e,neg_neg]

theorem read_count (hq : IsPrimitiveRoot q 22) (s : Lines q A V h w) (a : Vec) :
    value q A V w a = count q A V w (weightLine q a) := by
  have e : (∑ j ∈ (freqZeros V)ᶜ, wave q a j / wave q (wave q w) j) =
      -(∑ i ∈ V, weightLine q a i / w i) := by
    rw [reflect_sum V (fun j => wave q a j / wave q (wave q w) j),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i hi => reflected hq a i ((s.2.1 i).mpr hi))
  have t : -(∑ i ∈ Aᶜ, a i / wave q w i) =
      ∑ i ∈ Aᶜ, wave q (weightLine q a) i / wave q w i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [read_weight hq,neg_div]
  unfold value count
  rw [e,t,sub_eq_add_neg]

theorem one_test (hq : IsPrimitiveRoot q 22) (live : Live q A V)
    (s : Lines q A V h w) (p : Path q A V h d) :
    Radial q A V ↔ count q A V w d ≠ 0 := by
  rw [exact_test hq live s (restore_path hq p),read_count hq s,backward hq]

end Cyc22.LengthInterface.Boundary.Flux.Shore
end
