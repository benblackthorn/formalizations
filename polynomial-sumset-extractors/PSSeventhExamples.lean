module

public import PolynomialSums
public import Mathlib.FieldTheory.Finite.GaloisField
import PSResults
import PSExtractionSign
import PSNonempty

/-! Components of the seventh power, a two-bit projection and the splitting boundary. -/

public section
noncomputable section
namespace PolynomialSums.Examples

private def fieldCoordinates {n : ℕ} (hn : 0 < n) : V n ≃ₗ[F] GaloisField 2 n :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_pi, Fintype.card_fin, GaloisField.finrank 2 hn.ne'])

private theorem coordinate_nonzero {n : ℕ} (e : V n ≃ₗ[F] GaloisField 2 n) (i : Fin n) :
    (LinearMap.proj i).comp e.symm.toLinearMap ≠ 0 := by
  intro h
  have he : ((LinearMap.proj i).comp e.symm.toLinearMap) (e 1) = 1 := by simp
  rw [h, LinearMap.zero_apply] at he
  exact zero_ne_one he

/-- A coordinate of the seventh power resists splitting with the dot-product
correction. For the same correction its bias on uniform inputs is below one half. -/
theorem seventh_power_applied :
    ∃ n l : ℕ, 16 ≤ n ∧ n + 5 ≤ 2 * l ∧ l ≤ n ∧
      ∃ (e : V n ≃ₗ[F] GaloisField 2 n) (i : Fin n) (f : Coeff n 3) (p : Law n),
      (∀ x, eval f x = e.symm ((e x) ^ 7) i) ∧ p.MinEntropyAtLeast n ∧
      ¬ Splits l (fun x y => eval f (x + y) + x ⬝ᵥ y) ∧
      weightedBias p p 1 1 (fun x y => eval f (x + y) + x ⬝ᵥ y) < 1 / 2 := by
  obtain ⟨C, hC, power⟩ := seventh_power
  let n := 16 * C
  let l := 12 * C
  have hn : 0 < n := by unfold n; omega
  have hl : n + 5 ≤ 2 * l := by unfold n l; omega
  have hln : l ≤ n := by unfold n l; omega
  let e := fieldCoordinates hn
  let i : Fin n := ⟨0, hn⟩
  let T : GaloisField 2 n →ₗ[F] F := (LinearMap.proj i).comp e.symm.toLinearMap
  have hT : T ≠ 0 := coordinate_nonzero e i
  obtain ⟨f, hf, resistant⟩ := power n _ e T hT
  obtain ⟨p, hp, _⟩ := uniform_law (n := n) (k := n) Finset.univ (by simp [V, F, ZMod.card])
  obtain ⟨hnosplit, hb⟩ := resistant l n hl hln (by omega) (fun x y => x ⬝ᵥ y)
    ⟨id, id, fun _ _ => rfl⟩
  refine ⟨n, l, by unfold n; omega, hl, hln, e, i, f, p, hf, hp, hnosplit, ?_⟩
  have hscale : C * n * 1 ≤ (n - l) ^ 2 := by
    rw [show n - l = 4 * C by unfold n l; omega]
    unfold n
    exact le_of_eq (by ring)
  simpa only [LinearMap.zero_apply, add_zero, pow_one] using
    hb n 1 hln le_rfl le_rfl hscale p p hp hp 1 1 unit_weight unit_weight 0

/-- In dimension eight the trace splits at level six after a correction of rank at most ten.
At level seven every component resists corrections of rank below fourteen. -/
theorem seventh_boundary_applied :
    ∃ (e : V 8 ≃ₗ[F] GaloisField 2 8) (T : GaloisField 2 8 →ₗ[F] F),
      T ≠ 0 ∧ (∀ z, T (z ^ 2) = T z) ∧
      ∃ (H : V 8 → V 8 → F), TableRankAtMost 10 H ∧
        Splits 6 (fun x y => T ((e (x + y)) ^ 7) + H x y) := by
  let e := fieldCoordinates (n := 8) (by decide)
  exact ⟨e, (seventh_boundary 8 6 (by decide) (by decide) _ e).2 (by decide)⟩

/-- In nine dimensions the seventh power does not permute the field.
The first coordinate splits at level six after a correction of rank at most ten. -/
theorem seventh_boundary_odd :
    ∃ (e : V 9 ≃ₗ[F] GaloisField 2 9) (H : V 9 → V 9 → F), TableRankAtMost 10 H ∧
      Splits 6 (fun x y => e.symm ((e (x + y)) ^ 7) 0 + H x y) := by
  let e := fieldCoordinates (n := 9) (by decide)
  exact ⟨e, (seventh_boundary 9 6 (by decide) (by decide) _ e).1 (by decide)
    _ (coordinate_nonzero e 0)⟩

/-- In twelve dimensions use the last coordinate without assuming square invariance. -/
theorem seventh_boundary_even :
    ∃ (e : V 12 ≃ₗ[F] GaloisField 2 12) (H : V 12 → V 12 → F), TableRankAtMost 14 H ∧
      Splits 8 (fun x y => e.symm ((e (x + y)) ^ 7) 11 + H x y) := by
  let e := fieldCoordinates (n := 12) (by decide)
  exact ⟨e, (seventh_boundary 12 8 (by decide) (by decide) _ e).1 (by decide)
    _ (coordinate_nonzero e 11)⟩

/-- Project two coordinates and add two bits of the first input only.
At full entropy with b = 3 the scale inequality holds with equality. -/
theorem seventh_output_applied :
    ∃ t : ℕ, 46 ≤ t ∧ ∃ (e : V (2 + t) ≃ₗ[F] GaloisField 2 (2 + t)) (p : Law (2 + t)),
      p.MinEntropyAtLeast (2 + t) ∧
      let out := fun x y i => mainBits 2 t (e.symm ((e (x + y)) ^ 7)) i + mainBits 2 t x i
      jointTV p p out ≤ 3 / 16 ∧ jointTV p p (fun y x => out x y) ≤ 3 / 16 := by
  obtain ⟨C, hC, power⟩ := seventh_output
  let t := 48 * C - 2
  let l := 36 * C
  have ht : 2 + t = 48 * C := by unfold t; omega
  have hl : 2 + t + 5 ≤ 2 * l := by unfold l; omega
  have hk : l ≤ 2 + t := by unfold l; omega
  have scale : C * (2 + t) * 3 ≤ (2 + t - l) ^ 2 := by
    rw [show 2 + t - l = 12 * C by unfold l; omega, ht]
    exact le_of_eq (by ring)
  let e := fieldCoordinates (n := 2 + t) (by omega)
  let T := (mainBits 2 t).comp e.symm.toLinearMap
  have hT : Function.Surjective T := by
    intro x
    refine ⟨e (Fin.append x (0 : V t)), ?_⟩
    change mainBits 2 t (e.symm _) = _
    rw [e.symm_apply_apply]
    exact funext (Fin.append_left x (0 : V t))
  obtain ⟨p, hp, _⟩ := uniform_law (n := 2 + t) (k := 2 + t) Finset.univ
    (by simp [V, F, ZMod.card])
  refine ⟨t, by omega, e, p, hp, ?_⟩
  have he := power _ l (2 + t) 3 2 hl hk le_rfl (by decide) scale _ e T hT p p hp hp
    0 (fun _ _ => ⟨0, 0, by simp⟩) 0 (mainBits 2 t) 0
  norm_num [T] at he
  simpa only [map_add] using he

/-- At dimension and rank twenty-four, uniform laws attain the scale
2k = n + 24. Exercise both the collision estimate and the one-bit bound. -/
theorem seventh_collision_applied :
    ∃ (e : V 24 ≃ₗ[F] GaloisField 2 24) (p : Law 24), p.MinEntropyAtLeast 24 ∧
      let g := fun x y : V 24 => e.symm ((e (x + y)) ^ 7) 0 + x ⬝ᵥ y
      let out := fun x y (_ : Fin 1) => g x y
      let c := ∑ x, p.mass x ^ 2
      weightedBias p p 1 1 g ^ 2 ≤
        Real.sqrt (17 * (2 : ℝ) ^ 48 * c * c ^ 2) + Real.sqrt ((2 : ℝ) ^ 14 * c) ∧
      max (jointTV p p out) (jointTV p p (fun y x => out x y)) < 1 / 10 := by
  let e := fieldCoordinates (n := 24) (by decide)
  let T : GaloisField 2 24 →ₗ[F] F := (LinearMap.proj (0 : Fin 24)).comp e.symm.toLinearMap
  have hn : T ≠ 0 := coordinate_nonzero e 0
  obtain ⟨p, hp, _⟩ := uniform_law (n := 24) (k := 24) Finset.univ (by simp [V, F, ZMod.card])
  obtain ⟨hc, he⟩ := seventh_collision 24 24 _ e T hn p p (fun x y => x ⬝ᵥ y)
    ⟨id, id, fun _ _ => rfl⟩ 0
  simp only [LinearMap.zero_apply, add_zero] at hc he
  exact ⟨e, p, hp, hc 1 1 unit_weight unit_weight, he 24 le_rfl (by decide) hp hp⟩

/-- The first coordinate in eight bits vanishes on sums from a four-space. -/
theorem seventh_half_applied :
    ∃ (e : V 8 ≃ₗ[F] GaloisField 2 8) (A : Submodule F (V 8)), Module.finrank F A = 4 ∧
      (∀ x ∈ A, ∀ y ∈ A, e.symm ((e (x + y)) ^ 7) 0 = 0) := by
  let e := fieldCoordinates (n := 8) (by decide)
  let T : GaloisField 2 8 →ₗ[F] F := (LinearMap.proj (0 : Fin 8)).comp e.symm.toLinearMap
  have hn : T ≠ 0 := coordinate_nonzero e 0
  exact ⟨e, seventh_half 4 (by decide) _ e T hn⟩

end PolynomialSums.Examples
