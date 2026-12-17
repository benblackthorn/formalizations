module

public import PSRankTransfer
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Affine sections of the gradient graph via a common projection of two subspaces. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n a D : ℕ}

private def IsCoordinateStep (v : V n) : Prop :=
  v = 0 ∨ ∃ i, v = Pi.single i 1

private theorem missing_coordinate (U : Submodule F (V n)) (hU : Module.finrank F U < n) :
    ∃ i, Pi.single i 1 ∉ U := by
  by_contra! h
  have htop : U = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun F (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply]
    exact h i
  rw [htop] at hU
  simp [V] at hU

-- If no unit vector misses both spaces, take the difference of two unit vectors.
private theorem common_kernel_direction (U W : Submodule F (V (n + 1)))
    (hU : Module.finrank F U ≤ n) (hW : Module.finrank F W ≤ n) :
    ∃ (i : Fin (n + 1)) (v : V (n + 1)), v ∉ U ∧ v ∉ W ∧ v i = 1 ∧
      IsCoordinateStep (fun j => -v (i.succAbove j)) := by
  obtain ⟨i, hi⟩ := missing_coordinate U (Nat.lt_succ_of_le hU)
  obtain ⟨j, hj⟩ := missing_coordinate W (Nat.lt_succ_of_le hW)
  have hstep (k : Fin (n + 1)) :
      IsCoordinateStep (fun l => -(Pi.single k 1 : V (n + 1)) (k.succAbove l)) := by
    left
    funext l
    simp
  by_cases hiW : Pi.single i 1 ∈ W
  · by_cases hjU : Pi.single j 1 ∈ U
    · have hji : j ≠ i := by rintro rfl; exact hi hjU
      refine ⟨i, Pi.single i 1 - Pi.single j 1, ?_, ?_, ?_, ?_⟩
      · intro h
        exact hi (by simpa using U.add_mem h hjU)
      · intro h
        exact hj (by simpa using W.sub_mem hiW h)
      · simp [Pi.single_eq_of_ne hji.symm]
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
        right
        refine ⟨l, ?_⟩
        funext k
        simp [Pi.single_apply, Fin.succAbove_ne]
    · exact ⟨j, Pi.single j 1, hjU, hj, Pi.single_eq_same _ _, hstep j⟩
  · exact ⟨i, Pi.single i 1, hi, hiW, Pi.single_eq_same _ _, hstep i⟩

private def eliminate (i : Fin (n + 1)) (v : V (n + 1)) : V (n + 1) →ₗ[F] V n :=
  LinearMap.pi fun j =>
    LinearMap.proj (i.succAbove j) - v (i.succAbove j) • LinearMap.proj i

private theorem eliminate_step {i : Fin (n + 1)} {v : V (n + 1)}
    (hv : IsCoordinateStep (fun j => -v (i.succAbove j))) (k : Fin (n + 1)) :
    IsCoordinateStep (eliminate i v (Pi.single k 1)) := by
  by_cases hk : k = i
  · subst k
    convert hv using 1
    funext j
    simp [eliminate]
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
  right
  refine ⟨l, ?_⟩
  funext j
  simp [eliminate, Pi.single_apply, Fin.ne_succAbove]

private theorem eliminate_injective {i : Fin (n + 1)} {v : V (n + 1)}
    (hi : v i = 1) {X : V a →ₗ[F] V (n + 1)} (hX : Function.Injective X)
    (hv : v ∉ X.range) : Function.Injective ((eliminate i v).comp X) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have heq : X x = X x i • v := by
    funext k
    by_cases hk : k = i
    · simp [hk, hi]
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simpa [eliminate, sub_eq_zero, mul_comm] using congrFun hx j
  have hzero : X x i = 0 := by
    by_contra h
    exact hv ((X.range.smul_mem_iff (s := X x i) h).mp ⟨x, heq⟩)
  apply hX
  rw [map_zero, heq, hzero, zero_smul]

/-- Two subspaces of equal dimension have common coordinates with disjoint row supports.
Each elimination drops one coordinate or adds it to another coordinate. -/
private theorem common_projection (han : a ≤ n) (X Y : V a →ₗ[F] V n)
    (hX : Function.Injective X) (hY : Function.Injective Y) :
    ∃ π : V n →ₗ[F] V a, Function.Bijective (π.comp X) ∧ Function.Bijective (π.comp Y) ∧
      ∀ i, IsCoordinateStep (π (Pi.single i 1)) := by
  induction han with
  | refl =>
    exact ⟨LinearMap.id, ⟨hX, Finite.surjective_of_injective hX⟩,
      ⟨hY, Finite.surjective_of_injective hY⟩, fun i => Or.inr ⟨i, rfl⟩⟩
  | @step n han ih =>
    obtain ⟨i, v, hvX, hvY, hi, hv⟩ := common_kernel_direction X.range Y.range
      (by simpa [LinearMap.finrank_range_of_inj hX, V] using han)
      (by simpa [LinearMap.finrank_range_of_inj hY, V] using han)
    obtain ⟨π, hπX, hπY, hπ⟩ := ih _ _ (eliminate_injective hi hX hvX)
      (eliminate_injective hi hY hvY)
    refine ⟨π.comp (eliminate i v), hπX, hπY, ?_⟩
    intro k
    rw [LinearMap.comp_apply]
    rcases eliminate_step hv k with h | ⟨l, h⟩
    · left
      rw [h, map_zero]
    · rw [h]
      exact hπ l

private def observe (w : Fin a → V n) : V n →ₗ[F] V a :=
  LinearMap.pi fun i => dotProductEquiv F (Fin n) (w i)

/-- Coordinate differences of a pullback give the projected gradient pairing. -/
private theorem pairing_pullback (π : V n →ₗ[F] V a)
    (hπ : ∀ i, IsCoordinateStep (π (Pi.single i 1)))
    (P : Coeff a D) (p : Coeff n D) (hp : ∀ x, eval p x = eval P (π x)) (x w : V n) :
    dotProduct w (grad p x) = dotProduct (π w) (grad P (π x)) := by
  have heq : dotProductEquiv F (Fin n) (grad p x) =
      (dotProductEquiv F (Fin a) (grad P (π x))).comp π := by
    apply (Pi.basisFun F (Fin n)).ext
    intro j
    rw [Pi.basisFun_apply]
    change dotProduct (grad p x) (Pi.single j 1) =
      dotProduct (grad P (π x)) (π (Pi.single j 1))
    rw [dotProduct_single, mul_one]
    unfold grad
    rw [hp, hp, map_add]
    rcases hπ j with h | ⟨i, h⟩
    · rw [h, add_zero, CharTwo.add_self_eq_zero, dotProduct_zero]
    · rw [h, dotProduct_single, mul_one]
  rw [dotProduct_comm, dotProduct_comm (π w)]
  exact DFunLike.congr_fun heq w

private theorem observe_pullback (π : V n →ₗ[F] V a)
    (hπ : ∀ i, IsCoordinateStep (π (Pi.single i 1)))
    (w : Fin a → V n) (hw : ∀ i, π (w i) = Pi.single i 1)
    (P : Coeff a D) (p : Coeff n D) (hp : ∀ x, eval p x = eval P (π x))
    (f : Coeff n D) (x : V n) :
    observe w (grad (f + p) x) = observe w (grad f x) + grad P (π x) := by
  have hadd (y : V n) : eval (f + p) y = eval f y + eval p y := by
    simp only [eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hgrad : grad (f + p) x = grad f x + grad p x := by
    funext j
    simp only [grad, Pi.add_apply, hadd, add_add_add_comm]
  rw [hgrad, map_add]
  congr 1
  funext i
  change dotProduct (w i) (grad p x) = _
  rw [pairing_pullback π hπ P p hp, hw, single_dotProduct, one_mul]

/-- Parametrize the input projection of an n-dimensional subspace and a linear lift.
The annihilator of the vertical direction has the same dimension as the input projection. -/
private theorem section_coordinates (A : Submodule F (V n × V n))
    (hA : Module.finrank F A = n) :
    ∃ a ≤ n, Module.finrank F (((LinearMap.fst F (V n) (V n)).comp A.subtype).range) = a ∧
      ∃ X Y Z : V a →ₗ[F] V n, Function.Injective X ∧ Function.Injective Y ∧
        ∀ x y, (x, y) ∈ A → ∃ t, x = X t ∧
          ∀ u, dotProduct (Y u) y = dotProduct (Y u) (Z t) := by
  let input := (LinearMap.fst F (V n) (V n)).comp A.subtype
  let output := (LinearMap.snd F (V n) (V n)).comp A.subtype
  let vertical := output.comp input.ker.subtype
  have hinj : Function.Injective vertical := by
    intro z z' h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact (LinearMap.mem_ker.mp z.property).trans (LinearMap.mem_ker.mp z'.property).symm
    · exact h
  let a := Module.finrank F input.range
  let W := vertical.range.dualAnnihilator
  have hW : Module.finrank F W = a := by
    have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq vertical.range
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin] at hdim
    have hrank := input.finrank_range_add_finrank_ker
    rw [hA, add_comm] at hrank
    exact Nat.add_left_cancel (hdim.trans hrank.symm)
  have ha : a ≤ n := by simpa [V] using input.range.finrank_le
  let e : V a ≃ₗ[F] input.range := LinearEquiv.ofFinrankEq _ _ (by simp [V, a])
  have : Module.Free F W := Module.Free.of_divisionRing F W
  let b : V a ≃ₗ[F] W := LinearEquiv.ofFinrankEq _ _ (by simp [V, hW])
  let pairing := dotProductEquiv F (Fin n)
  let Y := pairing.symm.toLinearMap.comp (W.subtype.comp b.toLinearMap)
  obtain ⟨lift, hlift⟩ := input.rangeRestrict.exists_rightInverse_of_surjective
    input.range_rangeRestrict
  refine ⟨a, ha, rfl, input.range.subtype.comp e.toLinearMap, Y,
    output.comp (lift.comp e.toLinearMap),
    input.range.subtype_injective.comp e.injective,
    pairing.symm.injective.comp (W.subtype_injective.comp b.injective), ?_⟩
  intro x y hxy
  let z : A := ⟨(x, y), hxy⟩
  obtain ⟨t, ht⟩ := e.surjective (input.rangeRestrict z)
  refine ⟨t, congrArg Subtype.val ht.symm, ?_⟩
  have hker : z - lift (e t) ∈ input.ker := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact congrArg Subtype.val (ht.symm.trans (LinearMap.congr_fun hlift (e t)).symm)
  intro u
  have hmem : pairing (Y u) ∈ W := by
    change pairing (pairing.symm (b u).val) ∈ W
    rw [pairing.apply_symm_apply]
    exact (b u).property
  apply sub_eq_zero.mp
  rw [← dotProduct_sub]
  apply (Submodule.mem_dualAnnihilator _).mp hmem
  refine ⟨⟨_, hker⟩, ?_⟩
  exact map_sub output z (lift (e t))

private theorem section_flat_hits {k r : ℕ} {f : Coeff n D} (h : ProjectedSection k r f) :
    ∃ a, k ≤ a ∧ a ≤ n ∧ r ≤ a ∧ ∃ w : Fin a → V n,
      FlatHits k (fun g x => observe w (grad g x)) f := by
  obtain ⟨A, v, hA, hr, hcard⟩ := h
  obtain ⟨a, han, hdim, X, Y, Z, hX, hY, hcoord⟩ := section_coordinates A hA
  have hra : r ≤ a := hr.trans_eq hdim
  obtain ⟨π, hπX, hπY, hπ⟩ := common_projection han X Y hX hY
  choose u hu using fun i : Fin a => hπY.2 (Pi.single i 1)
  let w := fun i => Y (u i)
  let L := (observe w).comp Z
  let c := observe w v.2
  let S := {x : V n // (x, grad f x) - v ∈ A}
  let B := {t : V a // observe w (grad f (v.1 + X t)) = L t + c}
  have hmap (x : S) : ∃ t : B, x.val = v.1 + X t.val := by
    obtain ⟨t, hx, hy⟩ := hcoord (x.val - v.1) (grad f x.val - v.2) x.property
    have heq := sub_eq_iff_eq_add'.mp hx
    refine ⟨⟨t, ?_⟩, heq⟩
    rw [← heq]
    funext i
    change dotProduct (w i) (grad f x.val) = dotProduct (w i) (Z t) + dotProduct (w i) v.2
    rw [← sub_eq_iff_eq_add, ← dotProduct_sub]
    exact hy (u i)
  choose param hparam using hmap
  have hinj : Function.Injective param := by
    intro x y hxy
    apply Subtype.ext
    rw [hparam x, hparam y, hxy]
  have hB : 2 ^ k ≤ Nat.card B :=
    hcard.trans (Nat.card_le_card_of_injective param hinj)
  have hka : k ≤ a := by
    have hsize := hB.trans (Nat.card_le_card_of_injective
      (fun t : B => t.val) Subtype.val_injective)
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    simpa [Nat.card_eq_fintype_card, V, F, Fintype.card_fun, ZMod.card] using hsize
  exact ⟨a, hka, han, hra, w, v.1, X, ⟨π, hπX, observe_pullback π hπ w hu⟩, L, c, hB⟩

private theorem observation_bound (n a : ℕ) : Fintype.card (Fin a → V n) ≤ 2 ^ (1 * a * n) := by
  simp [V, F, ZMod.card, ← pow_mul, Nat.mul_comm]

/-- The prescribed-gradient estimate and transfer bound control intersections of the
gradient graph with all affine n-flats simultaneously. -/
theorem section_of_transfer (d : ℕ) (ht : GradientTransfer d) (hg : GradientTail d) :
    SectionTail d := by
  obtain ⟨C, hC, htransfer⟩ := ht hg 1
  refine ⟨C, hC, ?_⟩
  intro n k b hk hkn hn hb
  refine htransfer n k b hk hkn hn hb (fun a => Fin a → V n)
    (fun _ w f x => observe w (grad f x)) (fun a _ _ => observation_bound n a) _ ?_
  rintro f ⟨A, v, hA, hcard⟩
  have h : ProjectedSection k 0 f := ⟨A, v, hA, Nat.zero_le _, hcard⟩
  obtain ⟨a, hka, han, _, hits⟩ := section_flat_hits h
  exact ⟨a, hka, han, hits⟩

/-- A lower bound r on the dimension of the input projection gives a factor r
in the exponent of the probability bound for gradient graph sections. -/
theorem projected_tail_of_transfer (ht : ∀ d : ℕ, 2 ≤ d → RankTransfer d)
    (hg : ∀ d : ℕ, 2 ≤ d → GradientTail d) : ProjectedTail := by
  intro d hd
  obtain ⟨C, hC, htransfer⟩ := ht d hd (hg d hd) 1
  refine ⟨C, hC, ?_⟩
  intro n k r b hk hkr hrn hn hb
  refine htransfer n k r b hk hkr hrn hn hb (fun a => Fin a → V n)
    (fun _ w f x => observe w (grad f x)) (fun a _ _ => observation_bound n a) _ ?_
  intro f h
  obtain ⟨a, hka, han, hra, hits⟩ := section_flat_hits h
  exact ⟨a, hka, han, hra.trans (Nat.le_mul_of_pos_left a (by decide)), hits⟩

end PolynomialSums
