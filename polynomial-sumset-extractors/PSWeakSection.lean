module

public import PSWeakBuildData
import PSEvalProofs
import PSRare

/-! Weak programs that share an affine mask computation across equal prefix records. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n m p t s r : ℕ}

private def splitWord (p t : ℕ) : V (p + t) ≃ₗ[F] V p × V t where
  toEquiv := (Fin.appendEquiv p t).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem weak_of_directions {P : Program n m} (h : P.WeakOn ⊤) : P.IsWeak := by
  intro v hv mem
  obtain ⟨z, _, nonzero, kills⟩ := h v hv
  have past : P.strictPast v ≤ LinearMap.ker (LinearMap.applyₗ z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, ⟨hu, hne⟩, rfl⟩
    exact kills u hu hne
  exact nonzero (past mem)

private theorem error_le_mean {a : ℕ} (P : Program (a + s) m) (f : V (a + s) → F)
    (T : (V a × V s) ≃ᵃ[F] V (a + s)) (B : (V s → F) → ℝ)
    (h : ∀ u, ∃ E : Finset (V s),
      (E.card : ℝ) / 2 ^ s ≤ B (fun w => f (T (u, w))) ∧
      ∀ w ∉ E, P.run (T (u, w)) = f (T (u, w))) :
    programError f P ≤ uniformMean fun u => B (fun w => f (T (u, w))) := by
  let wrong (u : V a) (w : V s) := P.run (T (u, w)) ≠ f (T (u, w))
  have count : Nat.card {z // P.run z ≠ f z} = ∑ u, Nat.card {w // wrong u w} := by
    rw [← Nat.card_sigma]
    symm
    exact Nat.card_congr ((Equiv.subtypeProdEquivSigmaSubtype wrong).symm.trans
      (Equiv.subtypeEquiv T.toEquiv fun _ => Iff.rfl))
  rw [programError, count, Nat.cast_sum, pow_add, div_mul_eq_div_div_swap,
    uniformMean, ← Finset.card_univ, cube_size, Nat.cast_pow, Nat.cast_two]
  apply div_le_div_of_nonneg_right _ (pow_nonneg zero_le_two _)
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← div_eq_mul_inv]
  obtain ⟨E, bound, correct⟩ := h u
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (pow_nonneg zero_le_two _)) bound
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Finset.card_le_card fun w hw =>
    byContradiction fun he => (Finset.mem_filter.mp hw).2 (correct w he)

/-- One mask program works for every prefix in a given record, with the same exceptions. -/
private theorem shared_mask {B : (V s → F) → ℝ} (cost : MaskCost s B)
    (U : Submodule F (V n)) (X : V n →ᵃ[F] V p) (W : V n →ᵃ[F] V s)
    (lift : ∀ w, ∃ z ∈ U, W.linear z = w ∧ X.linear z = 0)
    (key : V p → V r) (L : V p →ₗ[F] F) (g : V p → V s → F)
    (diff : ∀ x x' w, key x = key x' → g x w = g x' w + L (x - x'))
    (c : V r) :
    ∃ (m : ℕ) (P : Program n m) (E : Finset (V s)),
      m < 2 ^ s ∧ P.WeakOn U ∧ ∀ x, key x = c →
        (E.card : ℝ) / 2 ^ s ≤ B (g x) ∧
        ∀ z, X z = x → W z ∉ E → P.run z = g x (W z) := by
  let x₀ := Function.invFun key c
  let correction := L.toAffineMap.comp (X - AffineMap.const F (V n) x₀)
  have available : ∀ w, ∃ z ∈ U, W.linear z = w ∧ correction.linear z = 0 := by
    intro w
    obtain ⟨z, hz, hw, hx⟩ := lift w
    refine ⟨z, hz, hw, ?_⟩
    change L (X.linear z - 0) = 0
    rw [hx, sub_zero, map_zero]
  obtain ⟨m, P, E, size, weak, bound, correct⟩ :=
    cost.2.2 (g x₀) n U W correction available
  refine ⟨m, P, E, size, weak, fun x hx => ?_⟩
  have same : key x = key x₀ := hx.trans (Function.invFun_eq ⟨x, hx⟩).symm
  have shift : g x = fun w => g x₀ w + L (x - x₀) := funext fun w => diff x x₀ w same
  constructor
  · rw [shift, cost.2.1]
    exact bound
  · intro z hz hw
    rw [correct z hw, diff x x₀ _ same, ← hz]
    rfl

private theorem graft_words (graft : WeakPrefixGraft) (X : V n →ᵃ[F] V p) (Y : V n →ᵃ[F] V t)
    (readX : Function.Surjective X.linear)
    (readY : ∀ y, ∃ z ∈ LinearMap.ker X.linear, Y.linear z = y)
    (key : V p → V r) (m : V r → V t → ℕ) (Q : ∀ c y, Program n (m c y))
    (size : ∀ c y, m c y < 2 ^ s)
    (weak : ∀ c y, (Q c y).WeakOn (LinearMap.ker X.linear ⊓ LinearMap.ker Y.linear)) :
    ∃ (k : ℕ) (P : Program n k), P.IsWeak ∧
      (∀ z, P.run z = (Q (key (X z)) (Y z)).run z) ∧ k ≤ 2 ^ p + 2 ^ (r + t + s) := by
  choose k middle legal run bound using fun c =>
    graft n t (2 ^ s - 1) (V t) (LinearMap.ker X.linear) Y readY id (m c) (Q c)
      fun y => ⟨weak c y, Nat.le_sub_one_of_lt (size c y)⟩
  have budget (c) : k c ≤ 2 ^ (t + s) := by
    refine (bound c).trans ?_
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, cube_size, pow_add]
    calc
      _ ≤ 2 ^ t + 2 ^ t * (2 ^ s - 1) := Nat.add_le_add_right (Nat.sub_le _ _) _
      _ = _ := by
        rw [Nat.add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (Nat.pow_pos (by decide : 0 < 2))]
  have available : ∀ x, ∃ z ∈ (⊤ : Submodule F (V n)), X.linear z = x := by
    intro x
    obtain ⟨z, hz⟩ := readX x
    exact ⟨z, Submodule.mem_top, hz⟩
  obtain ⟨k', P, hw, hr, hs⟩ :=
    graft n p (2 ^ (t + s)) (V r) ⊤ X available key k middle fun c => by
      rw [top_inf_eq]
      exact ⟨legal c, budget c⟩
  refine ⟨k', P, weak_of_directions hw, fun z => (hr z).trans (run _ z), hs.trans ?_⟩
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, cube_size, Nat.add_assoc r, ← pow_add]
  exact Nat.add_le_add_right (Nat.sub_le _ _) _

private theorem build_in_coordinates (graft : WeakPrefixGraft) {B : (V s → F) → ℝ}
    (cost : MaskCost s B) (T : ((V p × V t) × V s) ≃ᵃ[F] V n) (f : V n → F)
    (key : V p → V r) (L : V t → V p →ₗ[F] F)
    (diff : ∀ x x' y w, key x = key x' →
      f (T ((x, y), w)) = f (T ((x', y), w)) + L y (x - x')) :
    ∃ (k : ℕ) (P : Program n k), P.IsWeak ∧ k ≤ 2 ^ p + 2 ^ (r + t + s) ∧
      ∀ x y, ∃ E : Finset (V s),
        (E.card : ℝ) / 2 ^ s ≤ B (fun w => f (T ((x, y), w))) ∧
        ∀ w ∉ E, P.run (T ((x, y), w)) = f (T ((x, y), w)) := by
  let XY : V n →ᵃ[F] V p × V t := AffineMap.fst.comp T.symm.toAffineMap
  let X : V n →ᵃ[F] V p := AffineMap.fst.comp XY
  let Y : V n →ᵃ[F] V t := AffineMap.snd.comp XY
  let W : V n →ᵃ[F] V s := AffineMap.snd.comp T.symm.toAffineMap
  have directions (x : V p) (y : V t) (w : V s) :
      ∃ z, X.linear z = x ∧ Y.linear z = y ∧ W.linear z = w := by
    obtain ⟨z, hz⟩ := T.symm.linear.surjective ((x, y), w)
    refine ⟨z, ?_⟩
    change (T.symm.linear z).1.1 = x ∧ (T.symm.linear z).1.2 = y ∧ (T.symm.linear z).2 = w
    rw [hz]
    exact ⟨rfl, rfl, rfl⟩
  have readX : Function.Surjective X.linear := by
    intro x
    obtain ⟨z, hx, _⟩ := directions x 0 0
    exact ⟨z, hx⟩
  have readY : ∀ y, ∃ z ∈ LinearMap.ker X.linear, Y.linear z = y := by
    intro y
    obtain ⟨z, hx, hy, _⟩ := directions 0 y 0
    exact ⟨z, hx, hy⟩
  let U := LinearMap.ker X.linear ⊓ LinearMap.ker Y.linear
  have lift : ∀ w, ∃ z ∈ U, W.linear z = w ∧ X.linear z = 0 := by
    intro w
    obtain ⟨z, hx, hy, hw⟩ := directions 0 0 w
    exact ⟨z, ⟨hx, hy⟩, hw, hx⟩
  choose m Q E size weak good using fun c y =>
    shared_mask cost U X W lift key (L y) (fun x w => f (T ((x, y), w)))
      (fun x x' w => diff x x' y w) c
  obtain ⟨k, P, legal, run, budget⟩ := graft_words graft X Y readX readY key m Q size weak
  refine ⟨k, P, legal, budget, fun x y => ?_⟩
  obtain ⟨bound, correct⟩ := good (key x) y x rfl
  refine ⟨E (key x) y, bound, fun w hw => ?_⟩
  let z := T ((x, y), w)
  have coords : X z = x ∧ Y z = y ∧ W z = w := by
    change (T.symm z).1.1 = x ∧ (T.symm z).1.2 = y ∧ (T.symm z).2 = w
    rw [show T.symm z = ((x, y), w) from T.symm_apply_apply _]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hx, hy, hz⟩ := coords
  rw [run z, hx, hy, correct z hx (by rwa [hz]), hz]

/-- A good affine mask split gives a weak program with one middle tree per record
and one mask program per record and middle word. -/
theorem weak_section_build : WeakPrefixGraft → WeakResidualSplit → WeakSectionBuild := by
  intro graft residual p t s d b B cost f split
  rw [GoodMaskSplit, Nat.add_sub_cancel] at split
  obtain ⟨T, bound⟩ := split
  let A := (splitWord (p + t) s).toAffineEquiv.trans T
  obtain ⟨g, eval_g⟩ := exists_eval_comp_affine f A.toAffineMap
  obtain ⟨key, L, _, diff⟩ := residual p t s d (d + 2) le_rfl g
  let S := ((splitWord p t).symm.toAffineEquiv.prodCongr (AffineEquiv.refl F (V s))).trans T
  have section_eval (x : V p) (y : V t) (w : V s) :
      eval g (Fin.append (Fin.append x y) w) = eval f (S ((x, y), w)) := by
    rw [eval_g]
    let e := splitWord (p + t) s
    change eval f (T (e (e.symm (Fin.append x y, w)))) = _
    rw [e.apply_symm_apply]
    rfl
  obtain ⟨k, P, weak, budget, good⟩ :=
    build_in_coordinates graft cost S (eval f) key L fun x x' y w h => by
      rw [← section_eval, ← section_eval]
      exact diff x x' y w h
  refine ⟨k, P, weak, (error_le_mean P (eval f) T B ?_).trans bound, budget⟩
  intro u
  obtain ⟨⟨x, y⟩, rfl⟩ := (splitWord p t).symm.surjective u
  exact good x y

end PolynomialSums
