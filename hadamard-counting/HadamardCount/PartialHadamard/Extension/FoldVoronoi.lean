/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Extension.RegionGeometry
import HadamardCount.PartialHadamard.Good
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Voronoi cell `𝓕_k` is a fundamental domain of the period lattice

The period lattice `(π/2) · {m ∈ ℤ^k : ∑_a m_a even}`. Every point of `ℝ^k` has a nearest
lattice point, and the points equidistant from two lattice points lie on countably many
hyperplanes, of measure zero. So the closed Voronoi cell `𝓕_k` is a fundamental domain of
the lattice up to a null set.
-/

public section

namespace HadamardCount.PartialHadamard

open MeasureTheory
open scoped ENNReal Pointwise

/-- The vectors `m ∈ ℤ^k` with even coordinate sum. -/
@[expose]
def evenIntegers (k : ℕ) : AddSubgroup (Fin k → ℤ) where
  carrier := {m | Even (∑ i, m i)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change Even (∑ i, (x i + y i))
    rw [Finset.sum_add_distrib]
    exact hx.add hy
  neg_mem' := by
    intro x hx
    change Even (∑ i, -x i)
    rw [Finset.sum_neg_distrib]
    exact hx.neg

/-- `m ↦ a · m` from `ℤ^k` to `ℝ^k`, as an additive homomorphism. It is injective for
`a ≠ 0`. -/
@[expose]
noncomputable def scaleIntegerVectors {k : ℕ} (a : ℝ) :
    (Fin k → ℤ) →+ (Fin k → ℝ) where
  toFun m := fun i => a * (m i : ℝ)
  map_zero' := by ext i; simp
  map_add' := by intro m l; ext i; simp [mul_add]

/-- The period lattice `(π/2) · {m ∈ ℤ^k : ∑_a m_a even}`. -/
@[expose]
noncomputable def evenLattice (k : ℕ) : AddSubgroup (Fin k → ℝ) :=
  (evenIntegers k).map (scaleIntegerVectors (Real.pi / 2))

scoped instance evenLattice_countable (k : ℕ) : Countable (evenLattice k) := by
  let f (m : evenIntegers k) : evenLattice k :=
    ⟨scaleIntegerVectors (Real.pi/2) m.val, ⟨m.val, m.property, rfl⟩⟩
  apply Function.Surjective.countable (f := f)
  intro y
  obtain ⟨m, hm, hy⟩ := y.property
  exact ⟨⟨m, hm⟩, Subtype.ext hy⟩

private theorem normSq_ge_coord {k : ℕ} (θ : Fin k → ℝ) (i : Fin k) :
    (θ i)^2 ≤ squaredNorm θ :=
  Finset.single_le_sum (fun j _ => sq_nonneg (θ j)) (Finset.mem_univ i)

private theorem abs_le_sq_plus_one (x D : ℝ) (hD : 0 ≤ D) (hx : x^2 ≤ D) :
    |x| ≤ D+1 := by
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (show 0 < |x| + (D+1) by positivity)
  nlinarith [sq_abs x, sq_nonneg D]

private theorem weakly_closer_indices_finite {k : ℕ} (θ : Fin k → ℝ) :
    {m : Fin k → ℤ | Even (∑ i, m i) ∧
      squaredNorm (θ - scaleIntegerVectors (Real.pi / 2) m) ≤
        squaredNorm θ}.Finite := by
  classical
  let a : ℝ := Real.pi / 2
  let D := squaredNorm θ
  let B : ℤ := ⌈2 * (D+1)/a⌉
  have hD : 0 ≤ D := squaredNorm_nonneg θ
  have ha : 0 < a := div_pos Real.pi_pos (by norm_num)
  refine (Set.Finite.pi' (fun _ : Fin k => Set.finite_Icc (-B) B)).subset ?_
  intro m hm i
  have hleft := abs_le_sq_plus_one (θ i) D hD (normSq_ge_coord θ i)
  have hright := abs_le_sq_plus_one (θ i - a * (m i : ℝ)) D hD
    ((normSq_ge_coord (θ - scaleIntegerVectors a m) i).trans hm.2)
  have hab : |a * (m i : ℝ)| ≤ 2*(D+1) := by
    calc
      _ = |θ i - (θ i - a * (m i : ℝ))| := by congr 1; ring
      _ ≤ |θ i| + |θ i - a * (m i : ℝ)| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (θ i) (-(θ i - a * (m i : ℝ)))
      _ ≤ _ := by linarith
  have hB : |(m i : ℝ)| ≤ (B : ℝ) := by
    apply le_trans _ (Int.le_ceil _)
    rw [abs_mul, abs_of_pos ha] at hab
    exact (le_div_iff₀ ha).2 (by linarith)
  exact_mod_cast abs_le.mp hB

/-- Every point of `ℝ^k` has a nearest point of the period lattice. -/
theorem voronoiCell_nearest {k : ℕ} (θ : Fin k → ℝ) :
    ∃ m : Fin k → ℤ, Even (∑ i, m i) ∧
      θ - scaleIntegerVectors (Real.pi / 2) m ∈ voronoiCell k := by
  classical
  let a : ℝ := Real.pi / 2
  let S : Set (Fin k → ℤ) := {m | Even (∑ i, m i) ∧
    squaredNorm (θ - scaleIntegerVectors a m) ≤ squaredNorm θ}
  have hS : S.Finite := weakly_closer_indices_finite θ
  have h0 : (0 : Fin k → ℤ) ∈ S := by simp [S]
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image S
    (fun l => squaredNorm (θ - scaleIntegerVectors a l)) hS ⟨0, h0⟩
  refine ⟨m, hm.1, ?_⟩
  intro q hq
  have h := hmin (m + q)
  have he : Even (∑ i, (m+q) i) := (evenIntegers k).add_mem hm.1 hq
  have heq :
      (fun i => (θ - scaleIntegerVectors a m) i - Real.pi / 2 * (q i : ℝ)) =
        θ - scaleIntegerVectors a (m + q) := by
    funext i
    change θ i - a*(m i : ℝ) - a*(q i : ℝ) =
      θ i - a * (((m i + q i : ℤ)) : ℝ)
    push_cast
    ring
  rw [heq]
  by_contra! hbad
  exact (not_le_of_gt hbad) (h ⟨he, hbad.le.trans hm.2⟩)

private def evenPairing {k : ℕ} (u : Fin k → ℝ) :
    (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun θ := ∑ i, θ i * u i
  map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

private theorem normSq_sub_expand {k : ℕ} (θ u : Fin k → ℝ) :
    squaredNorm (θ - u) =
      squaredNorm θ - 2 * evenPairing u θ + squaredNorm u := by
  simp only [squaredNorm, evenPairing, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  change (θ i - u i)^2 = (θ i)^2 - 2*(θ i*u i) + (u i)^2
  ring

/-- For `u ≠ 0`, the points equidistant from `0` and `u` form a set of measure zero. -/
theorem voronoiCell_bisector_null {k : ℕ} (u : Fin k → ℝ) (hu : u ≠ 0) :
    volume {θ : Fin k → ℝ | squaredNorm θ = squaredNorm (θ - u)} = 0 := by
  classical
  let K := LinearMap.ker (evenPairing u)
  have hpos : 0 < squaredNorm u := by
    have he : ∃ i, u i ≠ 0 := by
      by_contra! h
      exact hu (funext h)
    obtain ⟨i, hi⟩ := he
    exact (sq_pos_of_ne_zero hi).trans_le (normSq_ge_coord u i)
  have hp : evenPairing u u = squaredNorm u := by
    simp [evenPairing, squaredNorm, pow_two]
  have hK : K ≠ ⊤ := by
    intro hKtop
    have hKu : u ∈ K := by rw [hKtop]; exact Submodule.mem_top
    change evenPairing u u = 0 at hKu
    exact hpos.ne' (hp.symm.trans hKu)
  have hsup :
      {θ : Fin k → ℝ | squaredNorm θ = squaredNorm (θ - u)} ⊆
        (fun x => x - ((1 : ℝ)/2) • u) ⁻¹' (K : Set (Fin k → ℝ)) := by
    intro θ hθ
    change squaredNorm θ = squaredNorm (θ-u) at hθ
    rw [normSq_sub_expand] at hθ
    change evenPairing u (θ - ((1 : ℝ)/2) • u) = 0
    rw [map_sub, map_smul, smul_eq_mul, hp]
    linarith
  apply measure_mono_null hsup
  rw [show (fun x : Fin k → ℝ => x - ((1:ℝ)/2) • u) =
    (fun x => x + -(((1:ℝ)/2) • u)) from funext fun x => sub_eq_add_neg _ _,
    measure_preimage_add_right]
  exact Measure.addHaar_submodule volume K hK

/-- The closed Voronoi cell `𝓕_k` is a fundamental domain of the period lattice up to a
null set. -/
theorem voronoiCell_isAddFundamentalDomain (k : ℕ) :
    IsAddFundamentalDomain (evenLattice k) (voronoiCell k) volume := by
  classical
  let L := evenLattice k
  let V := voronoiCell k
  refine IsAddFundamentalDomain.mk'' (voronoiCell_isClosed k).measurableSet.nullMeasurableSet
    (ae_of_all _ ?_) ?_ ?_
  · intro θ
    obtain ⟨m, hm, hθ⟩ := voronoiCell_nearest θ
    have hm' : scaleIntegerVectors (Real.pi / 2) m ∈ L := ⟨m, hm, rfl⟩
    refine ⟨⟨-scaleIntegerVectors (Real.pi / 2) m, L.neg_mem hm'⟩, ?_⟩
    change -scaleIntegerVectors (Real.pi / 2) m + θ ∈ V
    simpa [sub_eq_add_neg, add_comm] using hθ
  · intro g hg
    change volume ((g +ᵥ V) ∩ V) = 0
    have hsub : ((g +ᵥ V) ∩ V) ⊆
        {θ : Fin k → ℝ | squaredNorm θ = squaredNorm (θ - (g : Fin k → ℝ))} := by
      intro θ hθ
      have hgθ : θ - (g : Fin k → ℝ) ∈ V := by
        rcases hθ.1 with ⟨x, hx, h⟩
        change (g : Fin k → ℝ) + x = θ at h
        rw [← h, add_comm, add_sub_cancel_right]
        exact hx
      obtain ⟨m, hm, hgval⟩ := g.property
      have ha := hθ.2 m hm
      have hb := hgθ (-m) ((evenIntegers k).neg_mem hm)
      change squaredNorm θ ≤ squaredNorm (θ - scaleIntegerVectors (Real.pi / 2) m) at ha
      change squaredNorm (θ - (g : Fin k → ℝ)) ≤
        squaredNorm (θ - (g : Fin k → ℝ) - scaleIntegerVectors (Real.pi / 2) (-m)) at hb
      rw [hgval] at ha
      rw [map_neg, hgval, sub_neg_eq_add, sub_add_cancel] at hb
      exact le_antisymm ha hb
    exact measure_mono_null hsub (voronoiCell_bisector_null _ (by
      intro h
      exact hg (Subtype.ext h)))
  · intro g
    exact (measurePreserving_add_left volume (g : Fin k → ℝ)).quasiMeasurePreserving

end HadamardCount.PartialHadamard
