module

public import PSCutData
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod

/-! Resampling cut answers while preserving the suffix output. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {N a r t : ℕ}

private theorem exists_suffix_lift {A B : Submodule F (V N →ₗ[F] F)}
    {L : V N →ₗ[F] V a × V r} (hker : L.ker = A.dualCoannihilator)
    (hsurj : Function.Surjective L) (hAB : Disjoint A B) :
    ∃ R : V a × V r →ₗ[F] V N, (∀ p, L (R p) = p) ∧ ∀ p, R p ∈ B.dualCoannihilator := by
  have h : Function.Surjective (L.domRestrict B.dualCoannihilator) := by
    rw [LinearMap.surjective_domRestrict_iff hsurj, hker, codisjoint_iff,
      ← Subspace.dualCoannihilator_inf, hAB.symm.eq_bot, Submodule.dualCoannihilator_bot]
  obtain ⟨R, hR⟩ := (L.domRestrict B.dualCoannihilator).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h)
  exact ⟨B.dualCoannihilator.subtype.comp R, fun p => LinearMap.congr_fun hR p,
    fun p => (R p).property⟩

variable {L : V N →ₗ[F] V a × V r} {Y : V N →ₗ[F] V t}
    {Φ : V N → V a × V r → V N}

/-- At fixed answers, translating the corrected input in the kernel of `L` gives
a bijection between the preimages of any two values of the free coordinates. -/
private theorem transport_fiber_card (hsurj : Function.Surjective (L.prod Y))
    (answers : ∀ i p, L (Φ i p) = p) (undo : ∀ i p, Φ (Φ i p) (L i) = i)
    (p : V a × V r) (y : V t) :
    Nat.card {i // Y (Φ i p) = y} * 2 ^ t = 2 ^ N := by
  have equal (y' : V t) :
      Nat.card {i // Y (Φ i p) = y'} = Nat.card {i // Y (Φ i p) = y} := by
    obtain ⟨d, hd⟩ := hsurj (0, y - y')
    have hdL : L d = 0 := congrArg Prod.fst hd
    have hdY : Y d = y - y' := congrArg Prod.snd hd
    let shift (i : V N) := Φ (Φ i p + d) (L i)
    have move (i : V N) : Φ (shift i) p = Φ i p + d := by
      have fixed : L (Φ i p + d) = p := by rw [map_add, answers, hdL, add_zero]
      simpa only [fixed] using undo (Φ i p + d) (L i)
    have twice : Function.Involutive shift := by
      intro i
      change Φ (Φ (shift i) p + d) (L (shift i)) = i
      rw [move, add_assoc, ZModModule.add_self, add_zero,
        show L (shift i) = L i from answers _ _, undo]
    refine Nat.card_congr (Equiv.subtypeEquiv (twice.toPerm shift) ?_)
    intro i
    change Y (Φ i p) = y' ↔ Y (Φ (shift i) p) = y
    rw [move, map_add, hdY, ← eq_sub_iff_add_eq, sub_sub_cancel]
  have total := Nat.card_congr (Equiv.sigmaFiberEquiv fun i => Y (Φ i p))
  rw [Nat.card_sigma] at total
  simp only [equal, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, V, Nat.card_fun, Nat.card_fin, Nat.card_zmod] at total
  rw [mul_comm]
  exact total

private theorem transport_mean {σ : V N → F} (answers : ∀ i p, L (Φ i p) = p)
    (undo : ∀ i p, Φ (Φ i p) (L i) = i) (output : ∀ i p, σ (Φ i p) = σ i)
    (u : V a × V r → V t → F → ℝ) :
    uniformMean (fun i => u (L i) (Y i) (σ i)) =
      uniformMean fun p => uniformMean fun i => u p (Y (Φ i p)) (σ i) := by
  let J (q : V N × (V a × V r)) := (Φ q.1 q.2, L q.1)
  have twice : Function.Involutive J := by
    rintro ⟨i, p⟩
    exact Prod.ext (undo i p) (answers i p)
  have swap : (∑ p, ∑ i, u p (Y (Φ i p)) (σ i)) =
      ∑ _ : V a × V r, ∑ i, u (L i) (Y i) (σ i) := by
    simpa only [Fintype.sum_prod_type_right, Function.Involutive.coe_toPerm, J, answers,
      output] using Equiv.sum_comp (twice.toPerm J) fun q => u (L q.1) (Y q.1) (σ q.1)
  have hcard : (Fintype.card (V a × V r) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold uniformMean
  rw [← Finset.sum_div, swap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_assoc, mul_div_cancel_left₀ _ hcard]

/-- Resampling the cut answers preserves the joint distribution of the answers,
the free coordinates and the suffix output. A fixed suffix span gives parallel sections. -/
theorem cut_transport : CutTransport := by
  intro N a r t mode A σ stable L Y hker hsurj
  obtain ⟨W, disjoint, preserve, constant⟩ := stable
  have onto : Function.Surjective L := by
    intro p
    obtain ⟨i, hi⟩ := hsurj (p, 0)
    exact ⟨i, congrArg Prod.fst hi⟩
  choose! R rightInv vanishes using fun (B : Submodule F (V N →ₗ[F] F)) (h : Disjoint A B) =>
    exists_suffix_lift hker onto h
  let Φ (i : V N) : V a × V r →ᵃ[F] V N :=
    AffineMap.const F _ i + (R (W i)).toAffineMap.comp
      (AffineMap.id F _ - AffineMap.const F _ (L i))
  have formula (i : V N) (p : V a × V r) : Φ i p = i + R (W i) (p - L i) := rfl
  have answers (i p) : L (Φ i p) = p := by
    rw [formula, map_add, rightInv _ (disjoint i), add_sub_cancel]
  have fixed (i p) : W (Φ i p) = W i ∧ σ (Φ i p) = σ i := by
    apply preserve
    rw [formula, add_sub_cancel_left]
    exact vanishes _ (disjoint i) _
  have undo (i p) : Φ (Φ i p) (L i) = i := by
    rw [formula, answers, (fixed i p).1, formula, ← neg_sub p (L i), map_neg,
      add_neg_cancel_right]
  let g (z : V r) (i : V N) :=
    Y.toAffineMap.comp ((Φ i).comp ((AffineMap.id F (V a)).prod (AffineMap.const F _ z)))
  refine ⟨g, ?_, transport_mean (Y := Y) (Φ := fun i => Φ i) answers undo
    (fun i p => (fixed i p).2)⟩
  intro z
  refine ⟨fun x y => transport_fiber_card (Φ := fun i => Φ i) hsurj answers undo (x, z) y, ?_⟩
  intro strong i j
  simp only [g, AffineMap.comp_linear, Φ, AffineMap.add_linear, AffineMap.const_linear,
    AffineMap.sub_linear, constant strong i j]

end PolynomialSums
