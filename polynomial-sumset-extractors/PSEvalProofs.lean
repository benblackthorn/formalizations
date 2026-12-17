module

public import PSEval

/-! Squarefree expansion, coordinate differences and uniqueness on the binary cube. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n D : ℕ}

/-- Evaluation commutes with finite linear combinations of coefficient vectors. -/
theorem eval_sum_smul : EvalSumSmul := by
  intro a D ι s c f x
  simp only [eval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem eval_single (s : Term n D) (c : F) (x : V n) :
    eval (Pi.single s c) x = c * mon x s.val := by
  simp [eval, Pi.single_apply]

private theorem mon_insert (x : V n) (i : Fin n) (s : Finset (Fin n)) :
    mon x (insert i s) = x i * mon x s := by
  unfold mon
  by_cases hi : i ∈ s
  · have binary : ∀ b : F, b * b = b := by decide
    rw [Finset.insert_eq_of_mem hi, ← Finset.mul_prod_erase s x hi, ← mul_assoc, binary]
  · exact Finset.prod_insert hi

private theorem affine_apply (L : V n →ᵃ[F] F) (x : V n) :
    L x = (∑ i, L.linear (Pi.single i 1) * x i) + L 0 := by
  have hx : (∑ i, x i • (Pi.single i 1 : V n)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have linear := congrArg L.linear hx
  simp only [map_sum, map_smul, smul_eq_mul] at linear
  rw [congrFun L.decomp x, Pi.add_apply, ← linear]
  simp only [mul_comm]

private theorem exists_eval_affine_mul_mon (L : V n →ᵃ[F] F) (s : Term n D) :
    ∃ g : Coeff n (D + 1), ∀ x : V n, eval g x = L x * mon x s.val := by
  let base : Term n (D + 1) := ⟨s.val, Nat.le_succ_of_le s.property⟩
  let extend (i : Fin n) : Term n (D + 1) :=
    ⟨insert i s.val, (Finset.card_insert_le i s.val).trans (Nat.succ_le_succ s.property)⟩
  let c (i : Fin n) := L.linear (Pi.single i 1)
  let f (i : Fin n) : Coeff n (D + 1) := Pi.single (extend i) 1
  refine ⟨(∑ i, c i • f i) + Pi.single base (L 0), fun x => ?_⟩
  have add (p q : Coeff n (D + 1)) : eval (p + q) x = eval p x + eval q x := by
    simp only [eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [add, eval_sum_smul Finset.univ c f x, eval_single, affine_apply L x, add_mul,
    Finset.sum_mul]
  simp only [f, eval_single, base, extend, c, one_mul, mon_insert, mul_assoc]

/-- A product of at most D affine forms has a squarefree expansion through degree D. -/
theorem exists_eval_prod_affine : EvalProdAffine := by
  intro a D ι s L hs
  induction s using Finset.induction_on generalizing D with
  | empty =>
    let unit : Term a D := ⟨∅, Nat.zero_le D⟩
    exact ⟨Pi.single unit 1, fun x => by simp [eval_single, unit, mon]⟩
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hs
    cases D with
    | zero => exact absurd hs (Nat.not_succ_le_zero _)
    | succ D =>
      obtain ⟨f, hf⟩ := ih (Nat.le_of_succ_le_succ hs)
      choose g hg using fun t : Term a D => exists_eval_affine_mul_mon (L i) t
      refine ⟨∑ t, f t • g t, fun x => ?_⟩
      rw [eval_sum_smul Finset.univ f g x, Finset.prod_insert hi, ← hf x, eval, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [hg, mul_left_comm]

/-- Substitution of affine forms preserves the degree bound on the binary cube. -/
theorem exists_eval_comp_affine : EvalCompAffine := by
  intro a n D f A
  let L (i : Fin n) := (AffineMap.proj i : V n →ᵃ[F] F).comp A
  choose g hg using fun t : Term n D => exists_eval_prod_affine t.val L t.property
  refine ⟨∑ t, f t • g t, fun x => ?_⟩
  rw [eval_sum_smul Finset.univ f g x, eval]
  exact Finset.sum_congr rfl fun t _ => congrArg (f t * ·) (hg t x)

private theorem mon_shift (x : V n) (i : Fin n) (s : Term n D) :
    mon (x + Pi.single i 1) s.val + mon x s.val = tangent D x (Pi.single i 1) s := by
  have unchanged (t : Finset (Fin n)) (hi : i ∉ t) :
      mon (x + Pi.single i 1) t = mon x t := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hi), add_zero]
  simp only [tangent, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
  by_cases hi : i ∈ s.val
  · have factor (y : V n) : mon y s.val = y i * mon y (s.val.erase i) :=
      (Finset.mul_prod_erase s.val y hi).symm
    rw [ite_eq_left hi, factor, factor x, unchanged _ (Finset.notMem_erase _ _), ← add_mul,
      Pi.add_apply, Pi.single_eq_same, add_right_comm, CharTwo.add_self_eq_zero, zero_add, one_mul]
  · rw [ite_eq_right hi, unchanged _ hi, CharTwo.add_self_eq_zero]

/-- A shift in one coordinate gives the corresponding formal derivative. -/
theorem grad_eq_sum_tangent : GradEqSumTangent := by
  intro n D f x i
  unfold grad eval
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by rw [← mul_add, mon_shift]

/-- At the indicator of a set, only coefficients indexed by its subsets contribute. -/
theorem eval_injective : EvalInjective := by
  intro n D f g h
  funext ⟨s, hs⟩
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let x : V n := fun i => if i ∈ s then 1 else 0
    have eq := sub_eq_zero.mpr (congrFun h x)
    unfold eval at eq
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single (⟨s, hs⟩ : Term n D)] at eq
    · have one : mon x s = 1 := Finset.prod_eq_one fun i hi => ite_eq_left hi
      simpa only [one, mul_one, sub_eq_zero] using eq
    · intro t ht
      by_cases hsub : t.val ⊆ s
      · have hlt : t.val ⊂ s :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun e => ht (Subtype.ext e)⟩
        rw [ih t.val hlt t.property, sub_self]
      · obtain ⟨i, hit, his⟩ := Finset.not_subset.mp hsub
        have vanish : mon x t.val = 0 := Finset.prod_eq_zero hit (ite_eq_right his)
        rw [vanish, mul_zero, mul_zero, sub_self]

/-- A linear form times a translated polynomial in linear coordinates
has degree at most one more than the polynomial. -/
theorem lift_factor {t d : ℕ}
    (L : V n →ₗ[F] F) (π : V n →ₗ[F] V t) (a : V n)
    (w : Coeff t d) :
    ∃ q : Coeff n (d + 1), ∀ x, eval q x = L x * eval w (π (x - a)) := by
  let A : Option (Fin t) → V n →ᵃ[F] F
    | none => L.toAffineMap
    | some j => ((LinearMap.proj j).comp π).toAffineMap -ᵥ AffineMap.const F (V n) (π a j)
  have term (s : Term t d) : ∃ q : Coeff n (d + 1),
      ∀ x, eval q x = L x * mon (π (x - a)) s.val := by
    obtain ⟨q, hq⟩ := exists_eval_prod_affine (D := d + 1) (Finset.insertNone s.val) A
      (by rw [Finset.card_insertNone]; exact Nat.succ_le_succ s.property)
    refine ⟨q, fun x => ?_⟩
    rw [hq, Finset.prod_insertNone, map_sub]
    rfl
  choose q hq using term
  refine ⟨∑ s, w s • q s, fun x => ?_⟩
  rw [eval_sum_smul, eval, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [hq, mul_left_comm]

end PolynomialSums
