/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Submission.Transport
import Submission

/-!
# The reverse Minkowski theorem for lattices of any rank, and counts in balls

The included proof of the reverse Minkowski theorem, Theorem 1.2 of Regev and
Stephens-Davidowitz (`Submission.theorem_1_2`), covers a lattice of full rank. Transport
to coordinates on the span gives it for a discrete lattice `ℒ` of any rank in `ℝⁿ`: if every
sublattice of `ℒ` has determinant at least one, then `ρ_{1/σ}(ℒ) ≤ 3/2` with
`σ = 10(log rank ℒ + 2)`, and also with the rank replaced by any `d ≥ rank ℒ`.
Here `log` is `Real.log`, with `log 0 = 0`. The Gaussian mass of a translate of `ℒ`
is at most `ρ_s(ℒ)`. A lattice has finitely many sublattices of a given rank and
bounded determinant. For a lattice whose nonzero vectors have norm at least one, the file
proves Minkowski's second theorem in the form of a bounded set of independent vectors.
It also gives the bound `(4(⌈R⌉ + 1) + 2)^{rank}` on the number of its points in a ball
of radius `R`.
-/

public section

namespace HadamardCount.LatticePoints

open Module Real Matrix MeasureTheory
open ReverseMinkowski
open Submission.QuotientLattice
open scoped Real BigOperators

section Sublattices

/-- Transport from the coordinates on the real span preserves the norm. -/
lemma norm_toSpanMap {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ]
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ))) :
    ‖Submission.Transport.toSpanMap ℒ y‖ = ‖y‖ := by
  change ‖(((Submission.Transport.realSpanIso ℒ).symm y : realSpan ℒ) :
    EuclideanSpace ℝ (Fin n))‖ = ‖y‖
  have h1 : ‖(((Submission.Transport.realSpanIso ℒ).symm y : realSpan ℒ) :
      EuclideanSpace ℝ (Fin n))‖ =
      ‖(Submission.Transport.realSpanIso ℒ).symm y‖ := rfl
  rw [h1]
  exact ((Submission.Transport.realSpanIso ℒ).symm).norm_map y

/-- Transport to `EuclideanSpace ℝ (Fin (finrank ℤ ℒ))` preserves the Gaussian mass `ρ s`
of a discrete lattice `ℒ`. -/
theorem gaussianMass_transLattice_eq {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ] (s : ℝ) :
    ρ s (Submission.Transport.transLattice ℒ) = ρ s ℒ := by
  classical
  unfold ρ
  let e : ℒ ≃ Submission.Transport.transLattice ℒ :=
    (Submission.Transport.latticeEquiv ℒ).toEquiv
  have hnorm : ∀ y : ℒ,
      ‖((e y : Submission.Transport.transLattice ℒ) :
        EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ)))‖ = ‖(y :
          EuclideanSpace ℝ (Fin n))‖ := by
    intro y
    have hcoe := Submission.Transport.latticeEquiv_coe ℒ y
    change ‖((Submission.Transport.latticeEquiv ℒ y : Submission.Transport.transLattice ℒ) :
        EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ)))‖ = ‖(y :
          EuclideanSpace ℝ (Fin n))‖
    rw [hcoe]
    exact (Submission.Transport.realSpanIso ℒ).norm_map _
  calc
    (∑' z : Submission.Transport.transLattice ℒ,
        Real.exp (-Real.pi * ‖(z : EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ)))‖
          ^ 2 / s ^ 2))
        = ∑' y : ℒ,
            Real.exp (-Real.pi *
              ‖((e y : Submission.Transport.transLattice ℒ) :
                EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ)))‖ ^ 2 / s ^ 2) := by
          exact (Equiv.tsum_eq e (fun z : Submission.Transport.transLattice ℒ =>
            Real.exp (-Real.pi * ‖(z : EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ)))‖ ^ 2 /
              s ^ 2))).symm
    _ = ∑' y : ℒ, Real.exp (-Real.pi * ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 / s ^ 2) := by
          refine tsum_congr (fun y => ?_)
          rw [hnorm y]

/-- The reverse Minkowski theorem for a discrete lattice `ℒ` of any rank in
`EuclideanSpace ℝ (Fin n)`: if every sublattice of `ℒ` has determinant at least one, then
`ρ_{1/σ}(ℒ) ≤ 3/2` with `σ = 10(log rank ℒ + 2)` and `log 0 = 0`.
It is `Submission.theorem_1_2` transported to the span of `ℒ`. -/
theorem gaussianMass_le_three_halves_of_sublattice {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ]
    (h : ∀ ℒ' (_hℒℒ' : ℒ' ≤ ℒ) [DiscreteTopology ℒ'], determinant ℒ' ≥ 1) :
    let σ : ℝ := 10 * (Real.log (Module.finrank ℤ ℒ : ℝ) + 2)
    ρ (1 / σ) ℒ ≤ 3 / 2 := by
  classical
  let T := Submission.Transport.transLattice ℒ
  have : DiscreteTopology T := Submission.Transport.transLattice_discrete ℒ
  have hT_zl : IsZLattice ℝ T :=
    Submission.MainStable.isZLattice_of_finrank T (Submission.Transport.finrank_transLattice ℒ)
  have hT_det : ∀ N (_hNT : N ≤ T) [DiscreteTopology N], determinant N ≥ 1 := by
    intro N hNT _hDT
    have : DiscreteTopology (Submission.Transport.pullback ℒ N) :=
      Submission.Transport.pullback_discrete ℒ N
    have hdet : determinant N = determinant (Submission.Transport.pullback ℒ N) :=
      (Submission.Transport.det_pullback ℒ N).symm
    rw [hdet]
    exact h (Submission.Transport.pullback ℒ N)
      (Submission.Transport.pullback_le_lattice ℒ N hNT)
  have hmain := Submission.theorem_1_2 T hT_zl hT_det
  dsimp only at hmain ⊢
  rwa [gaussianMass_transLattice_eq ℒ] at hmain

/-- The same bound with `σ = 10(log d + 2)` for any `d` at least the rank of `ℒ`.
Here `log` is `Real.log`, with `log 0 = 0`. -/
theorem gaussianMass_le_three_halves_of_sublattice_of_le {n d : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ]
    (hrd : Module.finrank ℤ ℒ ≤ d)
    (h : ∀ ℒ' (_hℒℒ' : ℒ' ≤ ℒ) [DiscreteTopology ℒ'], determinant ℒ' ≥ 1) :
    let σ : ℝ := 10 * (Real.log (d : ℝ) + 2)
    ρ (1 / σ) ℒ ≤ 3 / 2 := by
  dsimp only
  let σ₀ : ℝ := 10 * (Real.log (Module.finrank ℤ ℒ : ℝ) + 2)
  let σ₁ : ℝ := 10 * (Real.log (d : ℝ) + 2)
  have hlog_nonneg : ∀ k : ℕ, 0 ≤ Real.log (k : ℝ) := by
    intro k
    rcases k with _ | k
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos k)
  have hlog_le : Real.log (Module.finrank ℤ ℒ : ℝ) ≤ Real.log (d : ℝ) := by
    by_cases hr0 : Module.finrank ℤ ℒ = 0
    · simp [hr0, hlog_nonneg d]
    · have hrpos : (0 : ℝ) < (Module.finrank ℤ ℒ : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hr0
      have hrd' : (Module.finrank ℤ ℒ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hrd
      exact Real.log_le_log hrpos hrd'
  have hσ₀_pos : 0 < σ₀ := by
    dsimp [σ₀]
    linarith [hlog_nonneg (Module.finrank ℤ ℒ)]
  have hσ₁_pos : 0 < σ₁ := by
    dsimp [σ₁]
    linarith [hlog_nonneg d]
  have hσ_le : σ₀ ≤ σ₁ := by
    dsimp [σ₀, σ₁]
    linarith
  have hinv_le : 1 / σ₁ ≤ 1 / σ₀ := one_div_le_one_div_of_le hσ₀_pos hσ_le
  have hinv_pos : 0 < 1 / σ₁ := one_div_pos.mpr hσ₁_pos
  have hmono : ρ (1 / σ₁) ℒ ≤ ρ (1 / σ₀) ℒ :=
    Submission.RhoBasics.rho_mono ℒ hinv_pos hinv_le
  exact le_trans hmono (gaussianMass_le_three_halves_of_sublattice ℒ h)

/-- For `s ≠ 0`, `e^{-π‖y - u‖²/s²}` is summable over the points `y` of a discrete lattice
`ℒ`. -/
theorem summable_translate_gaussianMass {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ]
    {s : ℝ} (hs : s ≠ 0) (u : EuclideanSpace ℝ (Fin n)) :
    Summable (fun y : ℒ => Real.exp (-Real.pi * ‖(y : EuclideanSpace ℝ (Fin n)) - u‖ ^ 2 /
      s ^ 2)) := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  let c : ℝ := Real.pi / (2 * s ^ 2)
  have hc : 0 < c := div_pos Real.pi_pos (by positivity)
  have hbase : Summable (fun y : ℒ =>
      Real.exp (Real.pi * ‖u‖ ^ 2 / s ^ 2) *
        Real.exp (-c * ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2)) :=
    (Commons.Lattice.Summable.summable_exp_neg_mul_norm_sq
      (E := EuclideanSpace ℝ (Fin n)) (L := ℒ) (c := c) hc).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun y => ?_) hbase
  rw [← Real.exp_add, Real.exp_le_exp]
  have htri : ‖(y : EuclideanSpace ℝ (Fin n))‖ ≤
      ‖(y : EuclideanSpace ℝ (Fin n)) - u‖ + ‖u‖ := by
    have := norm_add_le ((y : EuclideanSpace ℝ (Fin n)) - u) u
    simpa [sub_add_cancel] using this
  have hsq : ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
      2 * ‖(y : EuclideanSpace ℝ (Fin n)) - u‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    nlinarith [sq_nonneg (‖(y : EuclideanSpace ℝ (Fin n)) - u‖ - ‖u‖),
      norm_nonneg (y : EuclideanSpace ℝ (Fin n)),
      norm_nonneg ((y : EuclideanSpace ℝ (Fin n)) - u), norm_nonneg u]
  have hdiv : -(Real.pi / (2 * s ^ 2)) * ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≥
      -Real.pi * ‖(y : EuclideanSpace ℝ (Fin n)) - u‖ ^ 2 / s ^ 2 - Real.pi * ‖u‖ ^ 2
        / s ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ Real.pi / (2 * s ^ 2))
    have hpi_ne : (2 * s ^ 2) ≠ 0 := by positivity
    calc
      -Real.pi * ‖(y : EuclideanSpace ℝ (Fin n)) - u‖ ^ 2 / s ^ 2 - Real.pi *
        ‖u‖ ^ 2 / s ^ 2
          = -(Real.pi / (2 * s ^ 2) *
              (2 * ‖(y : EuclideanSpace ℝ (Fin n)) - u‖ ^ 2 + 2 * ‖u‖ ^ 2)) := by
            field_simp [hs2.ne']
            ring
      _ ≤ -(Real.pi / (2 * s ^ 2) * ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
            linarith
      _ = -(Real.pi / (2 * s ^ 2)) * ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by ring
  dsimp [c]
  linarith

/-- The Gaussian mass of a translate is at most that of the lattice:
`∑_{y ∈ ℒ} e^{-π‖y - u‖²/s²} ≤ ρ_s(ℒ)` for every `u` and `s > 0`, for a discrete lattice `ℒ`
of any rank. -/
theorem translate_mass_le_of_sublattice {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ]
    {s : ℝ} (hs : 0 < s) (u : EuclideanSpace ℝ (Fin n)) :
    (∑' y : ℒ, Real.exp (-Real.pi * ‖(y : EuclideanSpace ℝ (Fin n)) - u‖ ^ 2 / s ^ 2)) ≤
      ρ s ℒ := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (ℒ : Set _)
  let uPar := S.starProjection u
  let uPerp := Sᗮ.starProjection u
  have hdec : u = uPar + uPerp := proj_decomp S u
  have hle_pt : ∀ y : ℒ,
      Real.exp (-Real.pi * ‖(y : EuclideanSpace ℝ (Fin n)) - u‖ ^ 2 / s ^ 2) ≤
        Real.exp (-Real.pi * ‖(y : EuclideanSpace ℝ (Fin n)) - uPar‖ ^ 2 / s ^ 2) := by
    intro y
    rw [Real.exp_le_exp]
    have hyS : (y : EuclideanSpace ℝ (Fin n)) ∈ S := Submodule.subset_span y.2
    have huParS : uPar ∈ S := Submodule.starProjection_apply_mem S u
    have hsubS : (y : EuclideanSpace ℝ (Fin n)) - uPar ∈ S := Submodule.sub_mem S hyS huParS
    have huPerp_orth : -uPerp ∈ Sᗮ :=
      Submodule.neg_mem Sᗮ (Submodule.starProjection_apply_mem Sᗮ u)
    have heq : (y : EuclideanSpace ℝ (Fin n)) - u =
        ((y : EuclideanSpace ℝ (Fin n)) - uPar) + (-uPerp) := by
      rw [hdec]
      abel
    have hpyth : ‖(y : EuclideanSpace ℝ (Fin n)) - u‖ ^ 2 =
        ‖(y : EuclideanSpace ℝ (Fin n)) - uPar‖ ^ 2 + ‖-uPerp‖ ^ 2 := by
      rw [heq]
      exact norm_sq_orthogonal_add S hsubS huPerp_orth
    have hnorm_ge : ‖(y : EuclideanSpace ℝ (Fin n)) - uPar‖ ^ 2 ≤
        ‖(y : EuclideanSpace ℝ (Fin n)) - u‖ ^ 2 := by
      linarith [sq_nonneg ‖-uPerp‖]
    have hcoef : 0 ≤ Real.pi / s ^ 2 := (div_pos Real.pi_pos (sq_pos_of_ne_zero hs.ne')).le
    have hmul := mul_le_mul_of_nonneg_left hnorm_ge hcoef
    calc
      -Real.pi * ‖(y : EuclideanSpace ℝ (Fin n)) - u‖ ^ 2 / s ^ 2
          = -(Real.pi / s ^ 2 * ‖(y : EuclideanSpace ℝ (Fin n)) - u‖ ^ 2) := by ring
      _ ≤ -(Real.pi / s ^ 2 * ‖(y : EuclideanSpace ℝ (Fin n)) - uPar‖ ^ 2) := by linarith
      _ = -Real.pi * ‖(y : EuclideanSpace ℝ (Fin n)) - uPar‖ ^ 2 / s ^ 2 := by ring
  have hsum_le :
      (∑' y : ℒ, Real.exp (-Real.pi * ‖(y : EuclideanSpace ℝ (Fin n)) - u‖ ^ 2 / s ^ 2))
        ≤
        ∑' y : ℒ, Real.exp (-Real.pi * ‖(y : EuclideanSpace ℝ (Fin n)) - uPar‖ ^
          2 / s ^ 2) :=
    Summable.tsum_le_tsum hle_pt (summable_translate_gaussianMass ℒ hs.ne' u)
      (summable_translate_gaussianMass ℒ hs.ne' uPar)
  have hspan_le := Commons.Lattice.PoissonSummation.lattice_shifted_mass_le_rank
    ℒ s hs uPar (Submodule.starProjection_apply_mem S u)
  exact le_trans hsum_le hspan_le

private lemma pushforward_finrank_eq {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hMle : M ≤ L) :
    have : DiscreteTopology M :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M) hMle
    Module.finrank ℤ (Submission.Transport.pushforward L M hMle) = Module.finrank ℤ M := by
  classical
  have : DiscreteTopology M :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M) hMle
  let iso := Submission.Transport.realSpanIso L
  let N := Submission.Transport.pushforward L M hMle
  let φ : M →ₗ[ℤ] N := {
    toFun := fun m => ⟨iso ⟨(m : EuclideanSpace ℝ (Fin n)), mem_realSpan (hMle m.2)⟩,
      (Submission.Transport.mem_pushforward_iff L M hMle _).2 ⟨m, rfl⟩⟩
    map_add' := fun a b => by
      apply Subtype.ext
      have h1 : (⟨((a + b : M) : EuclideanSpace ℝ (Fin n)), mem_realSpan (hMle (a + b).2)⟩ :
          realSpan L) =
          ⟨(a : EuclideanSpace ℝ (Fin n)), mem_realSpan (hMle a.2)⟩ +
          ⟨(b : EuclideanSpace ℝ (Fin n)), mem_realSpan (hMle b.2)⟩ := Subtype.ext rfl
      exact (congrArg iso h1).trans (iso.map_add _ _)
    map_smul' := fun c a => by
      apply Subtype.ext
      have h1 : (⟨((c • a : M) : EuclideanSpace ℝ (Fin n)),
        mem_realSpan (hMle (c • a).2)⟩ :
          realSpan L) =
          c • (⟨(a : EuclideanSpace ℝ (Fin n)), mem_realSpan (hMle a.2)⟩ : realSpan L) :=
        Subtype.ext rfl
      exact (congrArg iso h1).trans (map_zsmul iso.toLinearEquiv.toLinearMap c _)
  }
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      have h1 : iso ⟨(a : EuclideanSpace ℝ (Fin n)), mem_realSpan (hMle a.2)⟩ =
          iso ⟨(b : EuclideanSpace ℝ (Fin n)), mem_realSpan (hMle b.2)⟩ :=
        congrArg Subtype.val hab
      exact Subtype.ext (congrArg (fun z : realSpan L => (z : EuclideanSpace ℝ (Fin n)))
        (iso.injective h1))
    · rintro ⟨y, hy⟩
      rcases (Submission.Transport.mem_pushforward_iff L M hMle y).1 hy with ⟨m, hm⟩
      exact ⟨m, Subtype.ext hm⟩
  exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ hbij)).symm

private lemma pushforward_gram_det {n r : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hMle : M ≤ L)
    (w : Fin r → EuclideanSpace ℝ (Fin n)) (hwM : ∀ i : Fin r, w i ∈ M)
    (hwspan : ∀ ⦃x⦄, x ∈ M → x ∈ Submodule.span ℤ (Set.range w))
    (C : ℝ) (hwdet : (Matrix.gram ℝ w).det ≤ C ^ 2) :
    have : DiscreteTopology M :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M) hMle
    ∃ w' : Fin r → EuclideanSpace ℝ (Fin (Module.finrank ℤ L)),
      (∀ i : Fin r, w' i ∈ Submission.Transport.pushforward L M hMle) ∧
      (∀ ⦃x⦄, x ∈ Submission.Transport.pushforward L M hMle →
        x ∈ Submodule.span ℤ (Set.range w')) ∧
      (Matrix.gram ℝ w').det ≤ C ^ 2 := by
  classical
  have : DiscreteTopology M :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M) hMle
  let w' : Fin r → EuclideanSpace ℝ (Fin (Module.finrank ℤ L)) := fun i =>
    Submission.Transport.realSpanIso L ⟨w i, mem_realSpan (hMle (hwM i))⟩
  refine ⟨w', ?_, ?_, ?_⟩
  · intro i
    exact (Submission.Transport.mem_pushforward_iff L M hMle (w' i)).2 ⟨⟨w i, hwM i⟩, rfl⟩
  · intro x hx
    rcases (Submission.Transport.mem_pushforward_iff L M hMle x).1 hx with ⟨m, rfl⟩
    rcases (Submodule.mem_span_range_iff_exists_fun (R := ℤ)).1 (hwspan m.2) with ⟨c, hc⟩
    refine (Submodule.mem_span_range_iff_exists_fun (R := ℤ)).2 ⟨c, ?_⟩
    have hsumW : (⟨(m : EuclideanSpace ℝ (Fin n)), mem_realSpan (hMle m.2)⟩ : realSpan L) =
        ∑ i : Fin r, (c i : ℝ) •
          (⟨w i, mem_realSpan (hMle (hwM i))⟩ : realSpan L) := by
      apply Subtype.ext
      rw [← hc]
      simp [Int.cast_smul_eq_zsmul]
    rw [hsumW, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(Submission.Transport.realSpanIso L).map_smul]
    simp [w', Int.cast_smul_eq_zsmul]
  · have hgram : Matrix.gram ℝ w' = Matrix.gram ℝ w := by
      ext a b
      dsimp [Matrix.gram, w']
      exact (Submission.Transport.realSpanIso L).inner_map_map _ _
    rw [hgram]
    exact hwdet

/-- A discrete lattice `L` has finitely many sublattices of rank `r` spanned over `ℤ` by `r`
vectors with Gram determinant at most `C²`. -/
theorem finite_sublattices_det_le_of_sublattice {n r : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] (C : ℝ) :
    {M : Submodule ℤ (EuclideanSpace ℝ (Fin n)) | M ≤ L ∧
      Module.finrank ℤ M = r ∧
      (∃ w : Fin r → EuclideanSpace ℝ (Fin n),
        (∀ i : Fin r, w i ∈ M) ∧
        (∀ ⦃x⦄, x ∈ M → x ∈ Submodule.span ℤ (Set.range w)) ∧
        (Matrix.gram ℝ w).det ≤ C ^ 2)}.Finite := by
  classical
  let k := Module.finrank ℤ L
  let L' := Submission.Transport.transLattice L
  have : DiscreteTopology L' := Submission.Transport.transLattice_discrete L
  have hZL' : IsZLattice ℝ L' :=
    Submission.MainStable.isZLattice_of_finrank L' (Submission.Transport.finrank_transLattice L)
  let T : Set (Submodule ℤ (EuclideanSpace ℝ (Fin k))) :=
    {N | N ≤ L' ∧ Module.finrank ℤ N = r ∧
      (∃ w : Fin r → EuclideanSpace ℝ (Fin k),
        (∀ i : Fin r, w i ∈ N) ∧
        (∀ ⦃x⦄, x ∈ N → x ∈ Submodule.span ℤ (Set.range w)) ∧
        (Matrix.gram ℝ w).det ≤ C ^ 2)}
  have hT : T.Finite := Commons.Lattice.Minimizer.finite_sublattices_det_le (n := k) (r := r) L' C
  let S : Set (Submodule ℤ (EuclideanSpace ℝ (Fin n))) :=
    {M | M ≤ L ∧ Module.finrank ℤ M = r ∧
      (∃ w : Fin r → EuclideanSpace ℝ (Fin n),
        (∀ i : Fin r, w i ∈ M) ∧
        (∀ ⦃x⦄, x ∈ M → x ∈ Submodule.span ℤ (Set.range w)) ∧
        (Matrix.gram ℝ w).det ≤ C ^ 2)}
  change S.Finite
  have : Finite T := hT
  let f : S → T := fun ⟨M, hM⟩ =>
    let hMle : M ≤ L := hM.1
    have : DiscreteTopology M :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M) hMle
    let N := Submission.Transport.pushforward L M hMle
    ⟨N, by
      refine ⟨Submission.Transport.pushforward_le_transLattice L M hMle, ?_, ?_⟩
      · rw [pushforward_finrank_eq L M hMle, hM.2.1]
      · rcases hM.2.2 with ⟨w, hwM, hwspan, hwdet⟩
        exact pushforward_gram_det L M hMle w hwM hwspan C hwdet⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩ hEq
    have hN :
        @Submission.Transport.pushforward n L _ M₁
          (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' :=
            M₁) hM₁.1) hM₁.1 =
        @Submission.Transport.pushforward n L _ M₂
          (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' :=
            M₂) hM₂.1) hM₂.1 :=
      congrArg Subtype.val hEq
    apply Subtype.ext
    apply le_antisymm
    · intro x hx
      have : DiscreteTopology M₁ :=
        Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M₁) hM₁.1
      have : DiscreteTopology M₂ :=
        Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M₂) hM₂.1
      have himg : Submission.Transport.realSpanIso L ⟨x, mem_realSpan (hM₁.1 hx)⟩ ∈
          Submission.Transport.pushforward L M₁ hM₁.1 :=
        (Submission.Transport.mem_pushforward_iff L M₁ hM₁.1 _).2 ⟨⟨x, hx⟩, rfl⟩
      rw [hN] at himg
      rcases (Submission.Transport.mem_pushforward_iff L M₂ hM₂.1 _).1 himg with ⟨m₂,
        hm₂⟩
      have hinj := (Submission.Transport.realSpanIso L).injective hm₂
      have hval : (m₂ : EuclideanSpace ℝ (Fin n)) = x :=
        congrArg (fun z : realSpan L => (z : EuclideanSpace ℝ (Fin n))) hinj
      exact hval ▸ m₂.2
    · intro x hx
      have : DiscreteTopology M₁ :=
        Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M₁) hM₁.1
      have : DiscreteTopology M₂ :=
        Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M₂) hM₂.1
      have himg : Submission.Transport.realSpanIso L ⟨x, mem_realSpan (hM₂.1 hx)⟩ ∈
          Submission.Transport.pushforward L M₂ hM₂.1 :=
        (Submission.Transport.mem_pushforward_iff L M₂ hM₂.1 _).2 ⟨⟨x, hx⟩, rfl⟩
      rw [← hN] at himg
      rcases (Submission.Transport.mem_pushforward_iff L M₁ hM₁.1 _).1 himg with ⟨m₁,
        hm₁⟩
      have hinj := (Submission.Transport.realSpanIso L).injective hm₁
      have hval : (m₁ : EuclideanSpace ℝ (Fin n)) = x :=
        congrArg (fun z : realSpan L => (z : EuclideanSpace ℝ (Fin n))) hinj
      exact hval ▸ m₁.2
  have : Finite S := Finite.of_injective f hf_inj
  exact Set.finite_coe_iff.mp inferInstance

/-- A discrete lattice `L` has finitely many sublattices of rank `r` and determinant at most `C`. -/
theorem finite_sublattices_of_det_le {n r : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] (C : ℝ) :
    {M : Submodule ℤ (EuclideanSpace ℝ (Fin n)) | ∃ (hM : M ≤ L),
      haveI := Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M) hM
      Module.finrank ℤ M = r ∧ determinant M ≤ C}.Finite := by
  by_cases hC : 0 ≤ C
  · refine (finite_sublattices_det_le_of_sublattice (n := n) (r := r) L C).subset ?_
    rintro M ⟨hM, hfin, hdet⟩
    have : DiscreteTopology M :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M) hM
    exact ⟨hM, hfin, Submission.Filtration.in_cand_of_det_le hfin C hC hdet⟩
  · have hEmpty : {M : Submodule ℤ (EuclideanSpace ℝ (Fin n)) | ∃ (hM : M ≤ L),
        haveI := Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M) hM
        Module.finrank ℤ M = r ∧ determinant M ≤ C} = ∅ := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hM, _, hdet⟩
      have : DiscreteTopology M :=
        Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M) hM
      have hpos := Submission.Uncrossing.det_pos (L := M)
      linarith
    rw [hEmpty]
    exact Set.finite_empty

private lemma volume_closedBall_unit_ge {d : ℕ} (hd : 0 < d) :
    (2 / Real.sqrt (d : ℝ)) ^ d ≤
      ENNReal.toReal (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  let E' := EuclideanSpace ℝ (Fin d)
  let c : ℝ := 1 / Real.sqrt (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsq_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hc_nonneg : 0 ≤ c := by positivity
  let f : E' → Fin d → ℝ := fun x => @WithLp.ofLp 2 (Fin d → ℝ) x
  have hp : MeasurePreserving f volume volume := PiLp.volume_preserving_ofLp (Fin d)
  let Q : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d => Set.Icc (-c) c)
  have hQ_meas : NullMeasurableSet Q (volume : Measure (Fin d → ℝ)) :=
    (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)).nullMeasurableSet
  have hvolQ : volume Q = (ENNReal.ofReal (2 * c)) ^ d := by
    dsimp [Q]
    rw [MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const]
    rw [Finset.card_univ, Fintype.card_fin]
  have hsub : f ⁻¹' Q ⊆ Metric.closedBall (0 : E') 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_coord : ∀ i : Fin d, (x i) ^ 2 ≤ c ^ 2 := by
      intro i
      have hi : x i ∈ Set.Icc (-c) c := hx i (Set.mem_univ i)
      have habs : |x i| ≤ c := abs_le.mpr hi
      calc
        (x i) ^ 2 = |x i| ^ 2 := (sq_abs (x i)).symm
        _ ≤ c ^ 2 := by nlinarith [abs_nonneg (x i), hc_nonneg]
    have hsum : ‖x‖ ^ 2 ≤ 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc
        ∑ i : Fin d, ‖x i‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ _i : Fin d, c ^ 2 := Finset.sum_le_sum (fun i _ => hx_coord i)
        _ = (d : ℝ) * c ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]
        _ = 1 := by
          dsimp [c]
          rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le]
          field_simp [hd_pos.ne']
    nlinarith [norm_nonneg x]
  have hvol_le : volume Q ≤ volume (Metric.closedBall (0 : E') 1) := by
    calc
      volume Q = volume (f ⁻¹' Q) := (hp.measure_preimage hQ_meas).symm
      _ ≤ volume (Metric.closedBall (0 : E') 1) := measure_mono hsub
  have hlt_top : volume (Metric.closedBall (0 : E') 1) ≠ ⊤ :=
    (isCompact_closedBall (0 : E') 1).measure_lt_top.ne
  have htoReal : ENNReal.toReal (volume Q) ≤
      ENNReal.toReal (volume (Metric.closedBall (0 : E') 1)) :=
    ENNReal.toReal_mono hlt_top hvol_le
  have hQ_real : ENNReal.toReal (volume Q) = (2 / Real.sqrt (d : ℝ)) ^ d := by
    rw [hvolQ, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    congr 1
    dsimp [c]
    ring
  rwa [hQ_real] at htoReal

private lemma one_le_successiveMinimum_of_sublattice {n : ℕ}
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology M]
    (hd : 0 < Module.finrank ℤ M)
    (h1 : ∀ v : M, v ≠ 0 → 1 ≤ ‖(v : EuclideanSpace ℝ (Fin n))‖)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ Module.finrank ℤ M) :
    1 ≤ Commons.Lattice.SuccessiveMinima.successiveMinimum (Submission.Transport.transLattice M)
      k := by
  classical
  let d := Module.finrank ℤ M
  let T := Submission.Transport.transLattice M
  have : DiscreteTopology T := Submission.Transport.transLattice_discrete M
  have hT_zl : IsZLattice ℝ T :=
    Submission.MainStable.isZLattice_of_finrank T (Submission.Transport.finrank_transLattice M)
  have hfinT : Module.finrank ℤ T = d := Submission.Transport.finrank_transLattice M
  rcases Commons.Lattice.SuccessiveMinima.exists_linearIndependent_eq T 1 (by omega)
      (by rw [hfinT]; exact hd) with ⟨f, hli, hbd⟩
  have hf0 : f 0 ≠ 0 := by
    intro h0
    have hzero : (f 0 : EuclideanSpace ℝ (Fin d)) = 0 := congrArg Subtype.val h0
    have hli0 := (Fintype.linearIndependent_iff.mp hli) (fun _ => 1) (by simp [hzero]) 0
    omega
  have hv_mem : Submission.Transport.toSpanMap M (f 0 : EuclideanSpace ℝ (Fin d)) ∈ M :=
    Submission.Transport.toSpanMap_mem_lattice M (f 0).2
  have hv_ne : (⟨Submission.Transport.toSpanMap M (f 0 : EuclideanSpace ℝ (Fin d)), hv_mem⟩ :
    M) ≠ 0 := by
    intro h0
    apply hf0
    apply Subtype.ext
    have hinj := Submission.Transport.toSpanMap_injective M
      ((congrArg Subtype.val h0).trans (Submission.Transport.toSpanMap M).map_zero.symm)
    exact hinj
  have hnorm1 : 1 ≤ ‖(f 0 : EuclideanSpace ℝ (Fin d))‖ := by
    rw [← norm_toSpanMap M (f 0 : EuclideanSpace ℝ (Fin d))]
    exact h1 ⟨_, hv_mem⟩ hv_ne
  have hlam1 : 1 ≤ Commons.Lattice.SuccessiveMinima.successiveMinimum T 1 :=
    le_trans hnorm1 (hbd 0)
  have hmono : Commons.Lattice.SuccessiveMinima.successiveMinimum T 1 ≤
      Commons.Lattice.SuccessiveMinima.successiveMinimum T k :=
    Commons.Lattice.SuccessiveMinima.successiveMinimum_mono T hk1 (by rw [hfinT]; exact hkd)
  exact le_trans hlam1 hmono

/-- If every nonzero vector of a discrete lattice `M` of rank `r > 0` has norm at least one,
Minkowski's second theorem gives `r` linearly independent vectors of `M`, each of norm at
most `(2√r)^r det M`. -/
theorem exists_indep_bounded_of_sublattice {n : ℕ}
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology M]
    (hd : 0 < Module.finrank ℤ M)
    (h1 : ∀ v : M, v ≠ 0 → 1 ≤ ‖(v : EuclideanSpace ℝ (Fin n))‖) :
    ∃ v : Fin (Module.finrank ℤ M) → EuclideanSpace ℝ (Fin n),
      (∀ j, v j ∈ M) ∧
      LinearIndependent ℝ v ∧
      (∀ j, ‖v j‖ ≤ (2 * Real.sqrt (Module.finrank ℤ M : ℝ)) ^ (Module.finrank ℤ M) *
        determinant M) := by
  classical
  let d := Module.finrank ℤ M
  let T := Submission.Transport.transLattice M
  have : DiscreteTopology T := Submission.Transport.transLattice_discrete M
  have hT_zl : IsZLattice ℝ T :=
    Submission.MainStable.isZLattice_of_finrank T (Submission.Transport.finrank_transLattice M)
  have hfinT : Module.finrank ℤ T = d := Submission.Transport.finrank_transLattice M
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  rcases Commons.Lattice.SuccessiveMinima.exact_realization T d hfinT with ⟨u, hu_li, hu_bd⟩
  have hmink := Commons.Lattice.Minkowski.minkowski_second_upper hd T hfinT
  have hcov : ZLattice.covolume T = determinant M := by
    rw [Submission.Poisson.covolume_eq_determinant hT_zl, Submission.Transport.det_transported M]
  have hlam_ge_one : ∀ i : Fin d,
      1 ≤ Commons.Lattice.SuccessiveMinima.successiveMinimum T (i.val + 1) := by
    intro i
    exact one_le_successiveMinimum_of_sublattice M hd h1 (by omega) i.isLt
  have hlam_d_nonneg : 0 ≤ Commons.Lattice.SuccessiveMinima.successiveMinimum T d :=
    le_trans zero_le_one (one_le_successiveMinimum_of_sublattice M hd h1 (by omega) le_rfl)
  have hlam_d_le_prod :
      Commons.Lattice.SuccessiveMinima.successiveMinimum T d ≤
        ∏ i : Fin d, Commons.Lattice.SuccessiveMinima.successiveMinimum T (i.val + 1) := by
    let last : Fin d := ⟨d - 1, by omega⟩
    have hlast_eq : last.val + 1 = d := by
      dsimp [last]
      omega
    have hsplit := Finset.mul_prod_erase Finset.univ
      (fun i : Fin d => Commons.Lattice.SuccessiveMinima.successiveMinimum T (i.val + 1))
      (Finset.mem_univ last)
    have hprod_ge : 1 ≤ ∏ i ∈ Finset.univ.erase last,
        Commons.Lattice.SuccessiveMinima.successiveMinimum T (i.val + 1) := by
      refine Finset.induction_on (Finset.univ.erase last) (by simp) ?_
      intro a s has ih
      rw [Finset.prod_insert has]
      exact one_le_mul_of_one_le_of_one_le (hlam_ge_one a) ih
    have hmul_le : Commons.Lattice.SuccessiveMinima.successiveMinimum T d * 1 ≤
        Commons.Lattice.SuccessiveMinima.successiveMinimum T d *
          ∏ i ∈ Finset.univ.erase last,
            Commons.Lattice.SuccessiveMinima.successiveMinimum T (i.val + 1) :=
      mul_le_mul_of_nonneg_left hprod_ge hlam_d_nonneg
    calc
      Commons.Lattice.SuccessiveMinima.successiveMinimum T d
          = Commons.Lattice.SuccessiveMinima.successiveMinimum T d * 1 := (mul_one _).symm
      _ ≤ Commons.Lattice.SuccessiveMinima.successiveMinimum T d *
            ∏ i ∈ Finset.univ.erase last,
              Commons.Lattice.SuccessiveMinima.successiveMinimum T (i.val + 1) := hmul_le
      _ = Commons.Lattice.SuccessiveMinima.successiveMinimum T (last.val + 1) *
            ∏ i ∈ Finset.univ.erase last,
              Commons.Lattice.SuccessiveMinima.successiveMinimum T (i.val + 1) := by
            rw [hlast_eq]
      _ = ∏ i : Fin d, Commons.Lattice.SuccessiveMinima.successiveMinimum T (i.val + 1) :=
            hsplit
  have hvol := volume_closedBall_unit_ge hd
  have hvol_pos : (0 : ℝ) < (2 / Real.sqrt (d : ℝ)) ^ d := by positivity
  have hprod_vol : Commons.Lattice.SuccessiveMinima.successiveMinimum T d *
      (2 / Real.sqrt (d : ℝ)) ^ d ≤ (2 : ℝ) ^ (2 * d) * determinant M := by
    calc
      Commons.Lattice.SuccessiveMinima.successiveMinimum T d * (2 / Real.sqrt (d : ℝ)) ^ d
          ≤ (∏ i : Fin d, Commons.Lattice.SuccessiveMinima.successiveMinimum T (i.val + 1)) *
              ENNReal.toReal (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
            exact mul_le_mul hlam_d_le_prod hvol hvol_pos.le
              (Finset.prod_nonneg (fun i _ => le_trans zero_le_one (hlam_ge_one i)))
      _ ≤ (2 : ℝ) ^ (2 * d) * ZLattice.covolume T := hmink
      _ = (2 : ℝ) ^ (2 * d) * determinant M := by rw [hcov]
  have hlam_d_bd : Commons.Lattice.SuccessiveMinima.successiveMinimum T d ≤
      (2 * Real.sqrt (d : ℝ)) ^ d * determinant M := by
    have hdiv := (le_div_iff₀ hvol_pos).mpr hprod_vol
    have hcoeff : (2 : ℝ) ^ (2 * d) * determinant M / (2 / Real.sqrt (d : ℝ)) ^ d =
        (2 * Real.sqrt (d : ℝ)) ^ d * determinant M := by
      have hsq_pos : (Real.sqrt (d : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd)).ne'
      rw [div_pow, show (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ d * (2 : ℝ) ^ d by
        rw [← pow_add]; ring_nf]
      rw [mul_pow]
      field_simp [hsq_pos]
    rwa [hcoeff] at hdiv
  let v : Fin d → EuclideanSpace ℝ (Fin n) :=
    fun j => Submission.Transport.toSpanMap M (u j : EuclideanSpace ℝ (Fin d))
  refine ⟨v, ?_, ?_, ?_⟩
  · intro j
    exact Submission.Transport.toSpanMap_mem_lattice M (u j).2
  · exact hu_li.map' (Submission.Transport.toSpanMap M)
      (LinearMap.ker_eq_bot.mpr (Submission.Transport.toSpanMap_injective M))
  · intro j
    rw [show v j = Submission.Transport.toSpanMap M (u j : EuclideanSpace ℝ (Fin d)) from rfl,
      norm_toSpanMap]
    have hj_le := Commons.Lattice.SuccessiveMinima.successiveMinimum_mono T
      (show j.val + 1 ≤ d from j.isLt) (by rw [hfinT])
    exact le_trans (hu_bd j) (le_trans hj_le hlam_d_bd)

/-- If every nonzero vector of a discrete lattice `M` has norm at least one, the closed ball
of radius `R` about the origin contains finitely many points of `M`, at most
`(4(⌈R⌉ + 1) + 2)^{rank M}`. -/
theorem ncard_inter_closedBall_le_of_sublattice {n : ℕ}
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology M]
    (h1 : ∀ v : M, v ≠ 0 → 1 ≤ ‖(v : EuclideanSpace ℝ (Fin n))‖)
    (R : ℝ) :
    ((M : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 R).Finite ∧
    ((M : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 R).ncard ≤
      (4 * (Nat.ceil R + 1) + 2) ^ (Module.finrank ℤ M) := by
  classical
  have hclosed : IsClosed (M : Set (EuclideanSpace ℝ (Fin n))) :=
    @AddSubgroup.isClosed_of_discreteTopology _ _ _ _ _ M.toAddSubgroup inferInstance
  have hfin : ((M : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 R).Finite := by
    rw [Set.inter_comm]
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall hclosed
  refine ⟨hfin, ?_⟩
  by_cases hd0 : Module.finrank ℤ M = 0
  · rw [hd0, pow_zero]
    have hbot : M = ⊥ := Submission.Filtration.eq_bot_of_finrank_zero hd0
    have hsub : ((M : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 R) ⊆ ({0} :
      Set _) := by
      intro x hx
      have hxM : x ∈ (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) := hbot ▸ hx.1
      simpa using (Submodule.mem_bot (R := ℤ)).mp hxM
    calc
      ((M : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 R).ncard
          ≤ ({(0 : EuclideanSpace ℝ (Fin n))} : Set _).ncard :=
            Set.ncard_le_ncard hsub (Set.finite_singleton 0)
      _ = 1 := Set.ncard_singleton 0
  · have hd : 0 < Module.finrank ℤ M := Nat.pos_of_ne_zero hd0
    let d := Module.finrank ℤ M
    let N := Nat.ceil R + 1
    have hN : 1 ≤ N := by omega
    have hRN : R ≤ (N : ℝ) := by
      have hceil : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
      have h1' : (Nat.ceil R : ℝ) ≤ (N : ℝ) := by
        dsimp [N]
        push_cast
        linarith
      exact le_trans hceil h1'
    let T := Submission.Transport.transLattice M
    have : DiscreteTopology T := Submission.Transport.transLattice_discrete M
    have hT_zl : IsZLattice ℝ T :=
      Submission.MainStable.isZLattice_of_finrank T (Submission.Transport.finrank_transLattice M)
    have hfinT : Module.finrank ℤ T = d := Submission.Transport.finrank_transLattice M
    let A := {v : T // ‖(v : EuclideanSpace ℝ (Fin d))‖ ≤ (N : ℝ)}
    let B := ((M : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 R)
    let g : B → A := fun x =>
      let mx : M := ⟨x.1, x.2.1⟩
      let y : T := Submission.Transport.latticeEquiv M mx
      ⟨y, by
        have hnorm : ‖(y : EuclideanSpace ℝ (Fin d))‖ = ‖x.1‖ := by
          have hcoe := Submission.Transport.latticeEquiv_coe M mx
          change ‖((Submission.Transport.latticeEquiv M mx : T) : EuclideanSpace ℝ (Fin d))‖ =
            ‖x.1‖
          rw [hcoe]
          exact (Submission.Transport.realSpanIso M).norm_map _
        rw [hnorm]
        have hxB : ‖x.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using x.2.2
        exact le_trans hxB hRN⟩
    have hg_inj : Function.Injective g := by
      intro x₁ x₂ hEq
      have hy : (g x₁).1 = (g x₂).1 := congrArg Subtype.val hEq
      have hm := (Submission.Transport.latticeEquiv M).injective hy
      exact Subtype.ext (congrArg (fun z : M => (z : EuclideanSpace ℝ (Fin n))) hm)
    have hcard_le : B.ncard ≤ Nat.card A := by
      rw [← Nat.card_coe_set_eq B]
      have : Finite B := hfin
      have hclosedT : IsClosed (T : Set (EuclideanSpace ℝ (Fin d))) :=
        @AddSubgroup.isClosed_of_discreteTopology _ _ _ _ _ T.toAddSubgroup inferInstance
      have hfinT_ball : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ) ∩
          (T : Set (EuclideanSpace ℝ (Fin d)))).Finite :=
        Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
          Metric.isBounded_closedBall hclosedT
      have : Finite (↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ) ∩
          (T : Set (EuclideanSpace ℝ (Fin d))))) := hfinT_ball
      have : Finite A := by
        let Sball := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ) ∩
            (T : Set (EuclideanSpace ℝ (Fin d))))
        let emb : A → Sball := fun v =>
          ⟨(v.1 : EuclideanSpace ℝ (Fin d)),
            ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using v.2, v.1.2⟩⟩
        refine Finite.of_injective emb ?_
        intro a b h
        exact Subtype.ext (Subtype.ext (congrArg (fun z : Sball =>
          (z : EuclideanSpace ℝ (Fin d))) h))
      exact Nat.card_le_card_of_injective g hg_inj
    have hcnt := Commons.Lattice.Counting.lattice_count_int T hfinT hd N hN
    have hfactor : ∀ i : Fin d,
        (Int.floor ((2 * (N : ℝ)) /
          Commons.Lattice.SuccessiveMinima.successiveMinimum T (i.val + 1))).toNat + 1 ≤
          2 * N + 1 := by
      intro i
      have hlam : 1 ≤ Commons.Lattice.SuccessiveMinima.successiveMinimum T (i.val + 1) :=
        one_le_successiveMinimum_of_sublattice M hd h1 (by omega) i.isLt
      have hdiv_le : (2 * (N : ℝ)) /
          Commons.Lattice.SuccessiveMinima.successiveMinimum T (i.val + 1) ≤ 2 * (N : ℝ) :=
        div_le_self (by positivity) hlam
      have hfl : Int.floor ((2 * (N : ℝ)) /
          Commons.Lattice.SuccessiveMinima.successiveMinimum T (i.val + 1)) ≤ (2 * N : ℤ) :=
        Int.floor_le_iff.mpr (by push_cast; linarith)
      omega
    have hprod_le :
        2 ^ (d - 1) * ∏ i : Fin d,
            ((Int.floor ((2 * (N : ℝ)) /
              Commons.Lattice.SuccessiveMinima.successiveMinimum T (i.val + 1))).toNat + 1) ≤
          (4 * N + 2) ^ d := by
      calc
        2 ^ (d - 1) * ∏ i : Fin d,
            ((Int.floor ((2 * (N : ℝ)) /
              Commons.Lattice.SuccessiveMinima.successiveMinimum T (i.val + 1))).toNat + 1)
            ≤ 2 ^ (d - 1) * ∏ _i : Fin d, (2 * N + 1) := by
              exact Nat.mul_le_mul_left _ (Finset.prod_le_prod (fun i _ => hfactor i))
        _ = 2 ^ (d - 1) * (2 * N + 1) ^ d := by
              simp [Finset.prod_const, Fintype.card_fin]
        _ ≤ 2 ^ d * (2 * N + 1) ^ d := by
              exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le d 1))
        _ = (4 * N + 2) ^ d := by
              rw [← mul_pow]
              congr 1
              ring
    exact le_trans hcard_le (le_trans hcnt hprod_le)

end Sublattices

end HadamardCount.LatticePoints
