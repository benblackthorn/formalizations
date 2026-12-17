module

public import PolynomialSums
import PSEvalProofs
import Mathlib.Algebra.Field.ZMod

/-! Gradient prescriptions on independent evaluations in a small linear space. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {a d m n t : ℕ}

private theorem independent_samples {E ι : Type} [AddCommGroup E] [Module F E]
    [Module.Finite F E] (v : ι → E) (S : Set ι) (ht : t ≤ spanDim (v '' S)) :
    ∃ X : Fin t → ι, Set.range X ⊆ S ∧ LinearIndependent F (v ∘ X) := by
  obtain ⟨w, hw, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq F (v '' S)
  have hmem : ∀ i : Fin t, ∃ x ∈ S, v x = w (Fin.castLE ht i) :=
    fun i => hw (Fin.castLE ht i)
  choose X hX hval using hmem
  refine ⟨X, Set.range_subset_iff.mpr hX, ?_⟩
  rw [show v ∘ X = w ∘ Fin.castLE ht from funext hval]
  exact hli.comp _ (Fin.castLE_injective ht)

private theorem linear_prescription {E G : Type} [AddCommGroup E] [Module F E]
    [AddCommGroup G] [Module F G] {v : Fin t → E} (hv : LinearIndependent F v)
    (w : Fin t → G) : ∃ L : E →ₗ[F] G, ∀ i, L (v i) = w i := by
  let B := Module.Basis.span hv
  obtain ⟨L, hL⟩ := (B.constr F w).exists_extend
  refine ⟨L, fun i => ?_⟩
  have h := LinearMap.congr_fun hL (B i)
  rw [LinearMap.comp_apply, Submodule.subtype_apply, B.constr_basis] at h
  simpa only [B, Module.Basis.coe_span_apply] using h

/-- Choose standard directions and dual forms that vanish on the given space. -/
private theorem transverse_forms (U : Submodule F (V a))
    (hn : n + Module.finrank F U ≤ a) :
    ∃ (g : Fin n → Fin a) (K : V a →ₗ[F] V n),
      (∀ x ∈ U, K x = 0) ∧ ∀ i, K (Pi.single (g i) 1) = Pi.single i 1 := by
  let e := Pi.basisFun F (Fin a)
  have hdim : n ≤ spanDim ((U.mkQ ∘ e) '' Set.univ) := by
    unfold spanDim
    rw [Set.image_univ, Set.range_comp, ← Submodule.map_span, e.span_eq,
      Submodule.map_top, LinearMap.range_eq_top.mpr U.mkQ_surjective, finrank_top]
    have h := U.finrank_quotient_add_finrank
    rw [Module.finrank_pi, Fintype.card_fin] at h
    omega
  obtain ⟨g, -, hg⟩ := independent_samples _ _ hdim
  obtain ⟨L, hL⟩ := linear_prescription hg (fun i => (Pi.single i 1 : V n))
  refine ⟨g, L.comp U.mkQ, ?_, fun i => ?_⟩
  · intro x hx
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hx,
      map_zero]
  · simpa only [Function.comp_apply, e, Pi.basisFun_apply, LinearMap.comp_apply] using hL i

private theorem interpolate {X : Fin t → V a} (hX : LinearIndependent F (values d ∘ X))
    (w : V t) : ∃ p : Coeff a d, ∀ i, eval p (X i) = w i := by
  obtain ⟨L, hL⟩ := linear_prescription hX w
  let B := Pi.basisFun F (Term a d)
  refine ⟨fun s => L (B s), fun i => ?_⟩
  have h := congrArg L (B.sum_repr (values d (X i)))
  rw [map_sum] at h
  rw [← hL i, Function.comp_apply, ← h]
  exact Finset.sum_congr rfl fun s _ => by
    rw [map_smul, smul_eq_mul, mul_comm, Pi.basisFun_repr]
    rfl

/-- On a list of independent evaluations, all the selected gradient entries can
be prescribed at once. Translating each interpolant cancels its own unit shift. -/
private theorem prescribe_gradients
    {X : Fin t → V a} (hX : LinearIndependent F (values d ∘ X))
    (hn : n + spanDim (Set.range X) ≤ a) :
    ∃ g : Fin n → Fin a, ∀ w : Fin t → V n, ∃ q : Coeff a (d + 1),
      ∀ j i, grad q (X j) (g i) = w j i := by
  obtain ⟨g, K, hzero, hunit⟩ := transverse_forms (Submodule.span F (Set.range X)) hn
  have hK (j : Fin t) : K (X j) = 0 :=
    hzero _ (Submodule.subset_span (Set.mem_range_self j))
  refine ⟨g, fun w => ?_⟩
  choose p hpval using fun i => interpolate hX (fun j => w j i)
  let e (i : Fin n) : V a := Pi.single (g i) 1
  have hterm (i : Fin n) : ∃ q : Coeff a (d + 1),
      ∀ x, eval q x = K x i * eval (p i) (x - e i) :=
    lift_factor ((LinearMap.proj i).comp K) LinearMap.id (e i) (p i)
  choose q hq using hterm
  have hsum (x : V a) : eval (∑ i, q i) x = ∑ i, K x i * eval (p i) (x - e i) := by
    simpa only [one_smul, one_mul, hq] using eval_sum_smul Finset.univ (fun _ => 1) q x
  refine ⟨∑ i, q i, fun j i => ?_⟩
  change eval _ (X j + e i) + eval _ (X j) = _
  rw [hsum, hsum, map_add, hK, zero_add, show K (e i) = Pi.single i 1 from hunit i]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_mul, add_sub_cancel_right, hpval]
  · intro r _ hri
    rw [Pi.single_eq_of_ne hri, zero_mul]
  · simp

private abbrev Samples (a d m t : ℕ) :=
  {X : Fin t → V a // LinearIndependent F (values d ∘ X) ∧ spanDim (Set.range X) ≤ m}

private theorem factor_samples (X : Samples a d m t) :
    ∃ (A : V m →ₗ[F] V a) (Y : Fin t → V m), A ∘ Y = X.val := by
  let U := Submodule.span F (Set.range X.val)
  have hdim : Module.finrank F U ≤ Module.finrank F (V m) := by
    rw [Module.finrank_pi, Fintype.card_fin]
    exact X.property.2
  obtain ⟨B, hB⟩ := finrank_le_iff_exists_linearMap.mp hdim
  let x (i : Fin t) : U := ⟨X.val i, Submodule.subset_span (Set.mem_range_self i)⟩
  refine ⟨U.subtype.comp B.leftInverse, B ∘ x, funext fun i => ?_⟩
  exact congrArg U.subtype (B.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hB) (x i))

/-- A linear parametrization and the preimages of the points encode the whole list. -/
private theorem card_samples (a d m t : ℕ) :
    Nat.card (Samples a d m t) ≤ 2 ^ (a * m + m * t) := by
  choose A Y hA using fun X : Samples a d m t => factor_samples X
  let B := Pi.basisFun F (Fin m)
  let code (X : Samples a d m t) := (A X ∘ B, Y X)
  have hinj : Function.Injective code := by
    intro X Z h
    have hmap : A X = A Z := B.ext fun i => congrFun (congrArg Prod.fst h) i
    have hpoints : Y X = Y Z := congrArg Prod.snd h
    exact Subtype.ext (by rw [← hA X, ← hA Z, hmap, hpoints])
  apply (Nat.card_le_card_of_injective code hinj).trans
  simp only [Nat.card_prod, V, F, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
    pow_add, pow_mul, le_refl]

/-- Adding a representative of an arbitrary array to a polynomial with prescribed
hits encodes both objects, once the witness list is given. -/
private theorem count_with_samples
    (P : Coeff a (d + 1) → Prop) (R : V a → V a) (hn : n + m ≤ a)
    (witness : ∀ f, P f → ∃ X : Samples a d m t, ∀ j, grad f (X.val j) = R (X.val j)) :
    Nat.card {f // P f} * 2 ^ (n * t) ≤
      2 ^ (a * m + m * t) * Nat.card (Coeff a (d + 1)) := by
  choose X hX using fun f : {f // P f} => witness f.val f.property
  choose g hprescribe using fun Z : Samples a d m t =>
    prescribe_gradients Z.property.1 ((Nat.add_le_add_left Z.property.2 n).trans hn)
  choose q hq using hprescribe
  let encode (p : {f // P f} × (Fin t → V n)) := (X p.1, p.1.val + q (X p.1) p.2)
  have hgrad (f r : Coeff a (d + 1)) (x : V a) (i : Fin a) :
      grad (f + r) x i = grad f x i + grad r x i := by
    simp only [grad, eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  have hinj : Function.Injective encode := by
    rintro ⟨f, u⟩ ⟨r, v⟩ h
    have heq : X f = X r := congrArg Prod.fst h
    have hsum : f.val + q (X f) u = r.val + q (X r) v := congrArg Prod.snd h
    rw [heq] at hsum
    have huv : u = v := by
      funext j i
      have hf := hX f j
      rw [heq] at hf
      have hval := congrArg (fun p => grad p ((X r).val j) (g (X r) i)) hsum
      rw [hgrad, hgrad, hf, hX, hq, hq] at hval
      exact add_left_cancel hval
    rw [huv] at hsum
    exact Prod.ext (Subtype.ext (add_right_cancel hsum)) huv
  have h := Nat.card_le_card_of_injective encode hinj
  have hcard : Nat.card (Fin t → V n) = 2 ^ (n * t) := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_fun, Nat.card_fin, Nat.card_zmod, pow_mul]
  rw [Nat.card_prod, Nat.card_prod, hcard] at h
  exact h.trans (Nat.mul_le_mul_right _ (card_samples a d m t))

private theorem rare_of_sample_bound
    {k b : ℕ} (R : V a → V a)
    (hrank : ∀ T : Finset (V a), 2 ^ (k / 2) ≤ T.card →
      t ≤ spanDim (values d '' (T : Set (V a))))
    (hbits : a * (a / 4) + (a / 4) * t + b ≤ (a - a / 4) * t) :
    Rare (Concentrated (D := d + 1) k R) b := by
  let P := Concentrated (D := d + 1) k R
  have witness : ∀ f, P f → ∃ X : Samples a d (a / 4) t,
      ∀ j, grad f (X.val j) = R (X.val j) := by
    rintro f ⟨T, hsize, hdim, hhits⟩
    obtain ⟨X, hsub, hli⟩ := independent_samples _ _ (hrank T hsize)
    have hsmall : spanDim (Set.range X) ≤ a / 4 :=
      (Submodule.finrank_mono (Submodule.span_mono hsub)).trans
        (show spanDim (T : Set (V a)) ≤ a / 4 by omega)
    exact ⟨⟨X, hli, hsmall⟩, fun j => hhits _ (hsub (Set.mem_range_self j))⟩
  have hcount := count_with_samples P R
    (Nat.sub_add_cancel (Nat.div_le_self a 4)).le witness
  let cost := a * (a / 4) + (a / 4) * t
  unfold Rare
  rw [← Nat.card_eq_fintype_card]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ cost from Nat.pow_pos (by decide))
  calc
    2 ^ cost * (Nat.card {f // P f} * 2 ^ b) = Nat.card {f // P f} * 2 ^ (cost + b) := by
      rw [pow_add _ cost b, mul_left_comm]
    _ ≤ Nat.card {f // P f} * 2 ^ ((a - a / 4) * t) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbits)
    _ ≤ _ := hcount

private theorem sample_budget {b : ℕ} (ha : a ≤ t) (hb : 4 * b ≤ a * t) :
    a * (a / 4) + (a / 4) * t + b ≤ (a - a / 4) * t := by
  have hflat := Nat.mul_le_mul_left a ((Nat.mul_div_le a 4).trans ha)
  rw [Nat.mul_left_comm] at hflat
  have hlist := Nat.mul_le_mul_right t (Nat.mul_div_le a 4)
  rw [Nat.mul_assoc] at hlist
  rw [Nat.sub_mul]
  omega

/-- The evaluation rank bound gives the gradient tail for hits in small linear spaces. -/
theorem concentration_of_rank (d : ℕ) (hd : 2 ≤ d) (hr : EvaluationRank d) :
    ConcentrationTail d := by
  obtain ⟨C, hC, hrank⟩ := hr
  let M := 3 ^ d * C
  have hM : 0 < M := Nat.mul_pos (Nat.pow_pos (by decide)) hC
  refine ⟨M * 4, Nat.mul_pos hM (by decide), ?_⟩
  intro a k b hk hka ha hb R
  have hk2 : 2 ≤ k := by
    apply (Nat.pow_le_pow_iff_left (by omega : d ≠ 0)).mp
    calc
      2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by decide) d
      _ ≤ M := Nat.le_mul_of_pos_right _ hC
      _ ≤ M * 4 := Nat.le_mul_of_pos_right _ (by decide)
      _ ≤ M * 4 * a := Nat.le_mul_of_pos_right _ (hk.trans hka)
      _ ≤ k ^ d := ha
  have hex : ∃ t, k ^ d ≤ M * t := ⟨k ^ d, Nat.le_mul_of_pos_left _ hM⟩
  let t := Nat.find hex
  have ht : k ^ d ≤ M * t := Nat.find_spec hex
  apply rare_of_sample_bound (t := t) R
  · intro T hT
    apply Nat.find_min' hex
    calc
      k ^ d ≤ (3 * (k / 2)) ^ d := Nat.pow_le_pow_left (by omega) d
      _ = 3 ^ d * (k / 2) ^ d := Nat.mul_pow _ _ _
      _ ≤ 3 ^ d * (C * spanDim (values d '' (T : Set (V a)))) :=
        Nat.mul_le_mul_left _ (hrank a (k / 2) (by omega) T hT)
      _ = M * spanDim (values d '' (T : Set (V a))) := (Nat.mul_assoc _ _ _).symm
  · apply sample_budget
    · have h := ha.trans ht
      rw [Nat.mul_assoc] at h
      exact (Nat.le_mul_of_pos_left a (by decide : 0 < 4)).trans
        (Nat.le_of_mul_le_mul_left h hM)
    · have h := hb.trans (Nat.mul_le_mul_left a ht)
      rw [Nat.mul_assoc, Nat.mul_left_comm a M] at h
      exact Nat.le_of_mul_le_mul_left h hM

end PolynomialSums
