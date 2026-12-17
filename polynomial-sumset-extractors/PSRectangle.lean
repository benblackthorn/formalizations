module

public import PSRankTransfer
import Mathlib.Algebra.Field.ZMod

/-! Splitting on a rectangle and the affine dimension of its sumset. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

open Module

variable {n a k D : ℕ}

private theorem outside_both {U W : Submodule F (V n)} (hU : U ≠ ⊤) (hW : W ≠ ⊤) :
    ∃ x, x ∉ U ∧ x ∉ W := by
  obtain ⟨x, hx⟩ := not_forall.mp (mt Submodule.eq_top_iff'.mpr hU)
  obtain ⟨y, hy⟩ := not_forall.mp (mt Submodule.eq_top_iff'.mpr hW)
  by_cases hxW : x ∈ W
  · by_cases hyU : y ∈ U
    · exact ⟨x + y, fun h => hx ((U.add_mem_iff_left hyU).mp h),
        fun h => hy ((W.add_mem_iff_right hxW).mp h)⟩
    · exact ⟨y, hyU, hy⟩
  · exact ⟨x, hx, hxW⟩

/-- A maximal subspace disjoint from both spaces complements the larger one. -/
private theorem common_complement (U W : Submodule F (V n)) (hdim : finrank F U ≤ finrank F W) :
    ∃ C : Submodule F (V n), Disjoint U C ∧ IsCompl W C := by
  let spaces := {C : Submodule F (V n) | Disjoint U C ∧ Disjoint W C}
  obtain ⟨C, ⟨hU, hW⟩, hmax⟩ := (Set.toFinite spaces).exists_maximal
    ⟨⊥, disjoint_bot_right, disjoint_bot_right⟩
  refine ⟨C, hU, hW, codisjoint_iff.mpr ?_⟩
  by_contra hWC
  have hUC : U ⊔ C ≠ ⊤ := by
    intro h
    have hc : IsCompl U C := ⟨hU, codisjoint_iff.mpr h⟩
    apply hWC
    apply Submodule.eq_top_of_disjoint W C _ hW
    exact (Submodule.finrank_add_eq_of_isCompl hc).ge.trans (Nat.add_le_add_right hdim _)
  obtain ⟨x, hxU, hxW⟩ := outside_both hUC hWC
  have hle : C ⊔ Submodule.span F {x} ≤ C := hmax
    ⟨hU.disjoint_sup_right_of_disjoint_sup_left (Submodule.disjoint_span_singleton_of_notMem hxU),
      hW.disjoint_sup_right_of_disjoint_sup_left (Submodule.disjoint_span_singleton_of_notMem hxW)⟩
    le_sup_left
  exact hxU (Submodule.mem_sup_right (hle (Submodule.mem_sup_right
    (Submodule.mem_span_singleton_self x))))

/-- The projection sends the chosen column differences to the coordinate vectors.
It is bijective on an enlarged space of row directions complementary to its kernel. -/
private theorem common_projection {S : Submodule F (V n)} (hdim : finrank F S ≤ a)
    {w : Fin a → V n} (hw : LinearIndependent F w) :
    ∃ U : Submodule F (V n), S ≤ U ∧ ∃ (e : V a ≃ₗ[F] U) (π : V n →ₗ[F] V a),
      Function.Bijective (fun t => π (e t)) ∧ ∀ i, π (w i) = Pi.single i 1 := by
  let W := Submodule.span F (Set.range w)
  have hWdim : finrank F W = a := by rw [finrank_span_eq_card hw, Fintype.card_fin]
  obtain ⟨C, hS, hW⟩ := common_complement S W (hdim.trans hWdim.ge)
  obtain ⟨U, hSU, hU⟩ := hS.exists_isCompl
  let basis : Basis (Fin a) F W := Basis.span hw
  let q := W.projectionOnto C hW
  let e : U ≃ₗ[F] V a := ((C.quotientEquivOfIsCompl U hU.symm).symm.trans
    (C.quotientEquivOfIsCompl W hW.symm)).trans basis.equivFun
  refine ⟨U, hSU, e.symm, basis.equivFun.toLinearMap.comp q,
    e.bijective.comp e.symm.bijective, ?_⟩
  intro i
  change basis.equivFun (W.projectionOnto C hW (w i)) = _
  rw [← Basis.coe_span_apply hw i, Submodule.projectionOnto_apply_left]
  funext j
  simp only [basis, Basis.equivFun_self, Pi.single_apply, eq_comm]

private theorem select_differences (B : Finset (V n)) (y₀ : V n) :
    ∃ w : Fin (finrank F (sideDirections B y₀)) → V n,
      LinearIndependent F w ∧ ∀ i, y₀ + w i ∈ B := by
  obtain ⟨v, hv, -, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq F
    (Set.range fun y : B => (y : V n) - y₀)
  refine ⟨v, hind, fun i => ?_⟩
  obtain ⟨y, hy⟩ := hv i
  rw [← hy, add_sub_cancel]
  exact y.property

/-- At the translated input `z = x + y₀`, compare each chosen column with the base column. -/
private def observe (g : V n → V n → F) (y₀ : V n) (w : Fin a → V n)
    (f : Coeff n D) (z : V n) : V a :=
  fun i => (eval f (z + w i) + g (z - y₀) (y₀ + w i)) + (eval f z + g (z - y₀) y₀)

private theorem observe_add (g : V n → V n → F) (y₀ : V n)
    {w : Fin a → V n} {π : V n →ₗ[F] V a} (hπ : ∀ i, π (w i) = Pi.single i 1)
    (P : Coeff a D) (p : Coeff n D) (hp : ∀ x, eval p x = eval P (π x))
    (f : Coeff n D) (z : V n) :
    observe g y₀ w (f + p) z = observe g y₀ w f z + grad P (π z) := by
  have eval_add (x : V n) : eval (f + p) x = eval f x + eval p x := by
    simp only [eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  funext i
  simp only [observe, Pi.add_apply, grad, eval_add, hp, map_add, hπ]
  ac_rfl

private theorem witness_bound (ha : 1 ≤ a) (han : a ≤ n) :
    Fintype.card (Bool × V n × (Fin a → V n)) ≤ 2 ^ (3 * a * n) := by
  have hn : n ≤ a * n := Nat.le_mul_of_pos_left n ha
  have hpos : 1 ≤ a * n := (ha.trans han).trans hn
  simp only [Fintype.card_prod, Fintype.card_bool, V, F, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  calc
    2 * (2 ^ n * (2 ^ n) ^ a) = 2 ^ (1 + (n + a * n)) := by
      rw [pow_add, pow_one, pow_add, mul_comm a, pow_mul]
    _ ≤ 2 ^ (3 * a * n) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [mul_assoc]
      omega

/-- Column differences cancel the row term and make the bilinear term linear in the row. -/
private theorem observe_split {A B : Finset (V n)} {f : Coeff n D} {g : V n → V n → F}
    {L : V n →ₗ[F] V n →ₗ[F] F} {r s : V n → F}
    (hsplit : ∀ x ∈ A, ∀ y ∈ B, eval f (x + y) + g x y = L x y + r x + s y)
    {y₀ : V n} (hy₀ : y₀ ∈ B) {w : Fin a → V n} (hw : ∀ i, y₀ + w i ∈ B) :
    ∃ (M : V n →ₗ[F] V a) (c : V a), ∀ x ∈ A, observe g y₀ w f (x + y₀) = M x + c := by
  refine ⟨LinearMap.pi fun i => L.flip (w i), fun i => s (y₀ + w i) + s y₀, ?_⟩
  intro x hx
  funext i
  simp only [observe, Pi.add_apply, LinearMap.pi_apply, LinearMap.flip_apply, add_sub_cancel_right]
  rw [add_assoc x, hsplit x hx _ (hw i), hsplit x hx _ hy₀, map_add]
  rw [add_add_add_comm, add_add_add_comm _ (r x), CharTwo.add_self_eq_zero, add_zero,
    add_right_comm (L x y₀), CharTwo.add_self_eq_zero, zero_add]

private theorem flat_count {A : Finset (V n)} {x₀ : V n} {U : Submodule F (V n)}
    (hU : sideDirections A x₀ ≤ U) (e : V a ≃ₗ[F] U) (P : V a → Prop)
    (hP : ∀ t, x₀ + (e t : V n) ∈ A → P t) :
    A.card ≤ Nat.card {t // P t} := by
  have covered (x : A) : ∃ t : {t // P t}, x₀ + (e t.val : V n) = x.val := by
    let u : U := ⟨x.val - x₀, hU (Submodule.subset_span (Set.mem_range_self x))⟩
    have ht : x₀ + (e (e.symm u) : V n) = x.val := by
      rw [e.apply_symm_apply]
      exact add_sub_cancel _ _
    exact ⟨⟨e.symm u, hP _ (ht.symm ▸ x.property)⟩, ht⟩
  choose t ht using covered
  rw [← Fintype.card_coe A, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective t ?_
  intro x y heq
  apply Subtype.ext
  rw [← ht x, ← ht y, heq]

/-- The larger affine span supplies all the column differences. Its dimension
is at least half the dimension of the sumset, and the enlarged flat contains every row. -/
private theorem larger_side {r : ℕ} {A B : Finset (V n)} {f : Coeff n D} {g : V n → V n → F}
    {L : V n →ₗ[F] V n →ₗ[F] F} {u v : V n → F}
    (hsplit : ∀ x ∈ A, ∀ y ∈ B, eval f (x + y) + g x y = L x y + u x + v y)
    (hA : 2 ^ k ≤ A.card) {x₀ y₀ : V n} (hy₀ : y₀ ∈ B)
    (hdim : finrank F (sideDirections A x₀) ≤ finrank F (sideDirections B y₀))
    (hspan : r ≤ finrank F (sideDirections A x₀ ⊔ sideDirections B y₀ : Submodule F (V n))) :
    ∃ a, k ≤ a ∧ a ≤ n ∧ r ≤ 2 * a ∧ ∃ w : Fin a → V n, FlatHits k (observe g y₀ w) f := by
  let a := finrank F (sideDirections B y₀)
  have hra : r ≤ 2 * a := by
    rw [two_mul]
    exact (hspan.trans (Submodule.finrank_add_le_finrank_add_finrank _ _)).trans
      (Nat.add_le_add_right hdim _)
  have han : a ≤ n := by
    simpa only [V, finrank_pi, Fintype.card_fin] using (sideDirections B y₀).finrank_le
  obtain ⟨w, hind, hw⟩ := select_differences B y₀
  obtain ⟨U, hU, e, π, hπ, hcoord⟩ := common_projection hdim hind
  let X := U.subtype.comp e.toLinearMap
  obtain ⟨M, c, hM⟩ := observe_split hsplit hy₀ hw
  have count : 2 ^ k ≤ Nat.card {t : V a //
      observe g y₀ w f (x₀ + y₀ + X t) = (M.comp X) t + (M x₀ + c)} := by
    refine hA.trans (flat_count hU e _ ?_)
    intro t ht
    change x₀ + X t ∈ A at ht
    rw [add_right_comm x₀ y₀, hM _ ht, map_add, LinearMap.comp_apply M,
      add_comm (M x₀), add_assoc]
  have hka : k ≤ a := by
    have hcard : Nat.card (V a) = 2 ^ a := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← hcard]
    exact count.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  exact ⟨a, hka, han, hra, w, x₀ + y₀, X, ⟨π, hπ, observe_add g y₀ hcoord⟩,
    M.comp X, M x₀ + c, count⟩

/-- For any fixed mask, the gradient estimate gives a splitting bound with exponent
proportional to `r * k ^ d` when the sumset has affine dimension at least `r`. -/
theorem span_tail_of_transfer (ht : ∀ d : ℕ, 2 ≤ d → RankTransfer d)
    (hg : ∀ d : ℕ, 2 ≤ d → GradientTail d) : SpanTail := by
  intro d hd
  obtain ⟨C, hC, bound⟩ := ht d hd (hg d hd) 3
  refine ⟨C, hC, ?_⟩
  intro n k r b hk hkr hrn hn hb g
  let ι := fun a => Bool × V n × (Fin a → V n)
  let T : ∀ a, ι a → Coeff n (d + 1) → V n → V a :=
    fun _ i => observe (if i.1 then Function.swap g else g) i.2.1 i.2.2
  refine bound n k r b hk hkr hrn hn hb ι T
    (fun _ hka han => witness_bound (hk.trans hka) han) _ ?_
  rintro f ⟨A, B, L, u, v, hA, hB, ⟨x₀, hx₀, y₀, hy₀, hspan⟩, hsplit⟩
  rcases le_total (finrank F (sideDirections A x₀)) (finrank F (sideDirections B y₀)) with h | h
  · obtain ⟨a, hka, han, hra, w, hw⟩ := larger_side hsplit hA hy₀ h hspan
    exact ⟨a, hka, han, hra, (false, y₀, w), hw⟩
  · have hswap : ∀ y ∈ B, ∀ x ∈ A, eval f (y + x) + Function.swap g y x =
        L.flip y x + v y + u x := by
      intro y hy x hx
      rw [add_comm y x, add_right_comm (L.flip y x)]
      exact hsplit x hx y hy
    rw [sup_comm] at hspan
    obtain ⟨a, hka, han, hra, w, hw⟩ := larger_side hswap hB hx₀ h hspan
    exact ⟨a, hka, han, hra, (true, x₀, w), hw⟩

end PolynomialSums
