module

public import BHT4LaurentAlgebra
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

public section

/- Use the real part of the algebra in the literal sense: membership
   means the complex-valued cast of the real function is Laurent.
   Squared coordinate distances lie in it by conjugation. -/
namespace BHT4Block.Density

open BHP3CRT.Cubic.Quintic.Phases

/-- Real functions on the torus whose complex values are finite Fourier sums. -/
noncomputable def realModes : Subalgebra ℝ C(Four, ℝ) where
  carrier := {f | Laurent (fun t => (f t : ℂ))}
  algebraMap_mem' := by
    intro r
    change Laurent (fun t => ((algebraMap ℝ C(Four, ℝ) r t : ℝ) : ℂ))
    simp only [algebraMap_apply]
    exact Laurent.constant _
  add_mem' := by
    intro f g hf hg
    change Laurent (fun t => ((f t + g t : ℝ) : ℂ))
    simp only [Complex.ofReal_add]
    exact Laurent.add hf hg
  mul_mem' := by
    intro f g hf hg
    change Laurent (fun t => ((f t * g t : ℝ) : ℂ))
    simp only [Complex.ofReal_mul]
    exact Laurent.mul hf hg

private theorem different (x y : Four) (h : x ≠ y) :
    ∃ a b c d : ℤ, mode a b c d x ≠ mode a b c d y := by
  by_contra bad
  have agree (a b c d : ℤ) : character x a b c d = character y a b c d := by
    apply Circle.coe_injective
    by_contra n
    exact bad ⟨a,b,c,d,n⟩
  apply h
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · simpa only [character, zpow_one, zpow_zero, one_mul, mul_one] using agree 1 0 0 0
  · simpa only [character, zpow_one, zpow_zero, one_mul, mul_one] using agree 0 1 0 0
  · simpa only [character, zpow_one, zpow_zero, one_mul, mul_one] using agree 0 0 1 0
  · simpa only [character, zpow_one, zpow_zero, one_mul, mul_one] using agree 0 0 0 1

theorem separates : realModes.SeparatesPoints := by
  intro x y h
  obtain ⟨a,b,c,d,ne⟩ := different x y h
  let u (t : Four) := mode a b c d t + (-(mode a b c d x))
  have hu : Laurent u := Laurent.add (Laurent.pure_mode a b c d)
    (Laurent.constant (-(mode a b c d x)))
  have cu : Continuous u := (continuous_mode a b c d).add continuous_const
  let f : C(Four, ℝ) :=
    ⟨fun t => Complex.normSq (u t), Complex.continuous_normSq.comp cu⟩
  have hf : f ∈ realModes := by
    change Laurent (fun t => ((Complex.normSq (u t) : ℝ) : ℂ))
    simp only [← Complex.mul_conj]
    exact Laurent.mul hu (Laurent.conjugate hu)
  have sep : f x ≠ f y := by
    change Complex.normSq (u x) ≠ Complex.normSq (u y)
    have z : u x = 0 := add_neg_cancel _
    rw [z, Complex.normSq_zero]
    intro e
    have hy : u y = 0 := Complex.normSq_eq_zero.mp e.symm
    apply ne
    symm
    apply sub_eq_zero.mp
    simpa only [sub_eq_add_neg] using hy
  exact ⟨(fun t => f t), ⟨f,hf,rfl⟩, sep⟩

theorem approximate (f : Four → ℝ) (hf : Continuous f) (ε : ℝ) (he : 0 < ε) :
    ∃ g : Four → ℝ, Laurent (fun t => (g t : ℂ)) ∧ ∀ t, ‖g t - f t‖ < ε := by
  obtain ⟨g,near⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      realModes separates f hf ε he
  exact ⟨(g : Four → ℝ), g.property, near⟩

end BHT4Block.Density
