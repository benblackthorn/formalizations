/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.Statements.Counting
public import HadamardCount.Counting.Cyclotomic.CyclotomicBasic
import HadamardCount.Counting.Cyclotomic.GramTrace

/-!
# The Gram conditions as matrix equations

After a complex embedding `σ` applied entrywise (`complexEntries`), the Gram condition
of `cyclotomicRealizationsInField` is `A A* = G` and that of
`butsonHadamardMatricesEntrywise` is `H H* = n I`. A `q`-th root of unity `x` has
`Tr(x x̄) = φ(q)`, so the `q`-th roots of unity form an alphabet with `Tr(x x̄) ≤ K²`
when `K ≥ √φ(q)`. There are two distinct Butson Hadamard matrices of order two over
the square roots of unity.
-/

public section

open scoped BigOperators ComplexConjugate HadamardCount.Counting.Cyclotomic
noncomputable section
namespace HadamardCount.Counting.Cyclotomic
variable (q : ℕ) [NeZero q]

theorem cyclotomicRealizationsInField_iff_matrix {t n : ℕ} (σ : field q →ₐ[ℚ] ℂ)
    (G : Matrix (Fin t) (Fin t) (O q)) (A : Matrix (Fin t) (Fin n) (O q)) :
    A ∈ cyclotomicRealizationsInField q G ↔
      complexEntries q σ A * (complexEntries q σ A).conjTranspose = complexEntries q σ G := by
  have e (i k : Fin t) : σ (∑ c, inc q (A i c) * bar q (inc q (A k c))) =
      (complexEntries q σ A * (complexEntries q σ A).conjTranspose) i k := by
    simp only [map_sum, map_mul, embed_bar, Matrix.mul_apply, Matrix.conjTranspose_apply,
      complexEntries]; rfl
  constructor
  · intro h
    apply Matrix.ext
    intro i k
    exact (e i k).symm.trans (congrArg σ (h i k))
  · intro h i k
    apply σ.injective
    exact (e i k).trans (congrFun (congrFun h i) k)

omit [NeZero q] in
theorem butsonHadamardMatricesEntrywise_iff_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A ∈ butsonHadamardMatricesEntrywise q n ↔ (∀ i j, (A i j)^q=1) ∧
      A*A.conjTranspose = (n:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have e (i k : Fin n) : ((n:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) i k =
      if i=k then (n:ℂ) else 0 := by
    by_cases hi : i=k <;> simp [Matrix.smul_apply, hi]
  constructor
  · intro h; refine ⟨h.1,?_⟩
    apply Matrix.ext
    intro i k
    exact (h.2 i k).trans (e i k).symm
  · intro h; refine ⟨h.1,?_⟩
    intro i k
    exact (congrFun (congrFun h.2 i) k).trans (e i k)

theorem complex_root_iff {z : ℂ} (σ : field q →ₐ[ℚ] ℂ) :
    z^q=1 ↔ ∃ x ∈ rootAlphabet q, σ (inc q x)=z := by
  classical
  let η := IsCyclotomicExtension.zeta q ℤ (O q)
  have hη : IsPrimitiveRoot η q := IsCyclotomicExtension.zeta_spec ..
  let π : O q →+* ℂ := σ.toRingHom.comp (inc q)
  have hπ : Function.Injective π :=
    σ.injective.comp (CyclotomicRing.adjoin_algebra_injective q ℤ ℚ)
  have hβ : IsPrimitiveRoot (π η) q := hη.map_of_injective hπ
  constructor
  · intro hz
    obtain ⟨k,hk,he⟩ := hβ.eq_pow_of_pow_eq_one hz
    refine ⟨η^k,Finset.mem_image.mpr ⟨⟨k,hk⟩,Finset.mem_univ _,rfl⟩,?_⟩
    change π (η^k)=z
    rw [map_pow]; exact he
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    change (π (η^i.val))^q=1
    rw [←map_pow,←pow_mul,Nat.mul_comm,pow_mul,hη.pow_eq_one,one_pow,map_one]

/-- Every `q`-th root of unity `x` in `𝒪` has `Tr(x x̄) = φ(q)`. -/
theorem rootAlphabet_trace (x : O q) (hx : x ∈ rootAlphabet q) :
    trace q (inc q x * bar q (inc q x)) = (q.totient:ℚ) := by
  classical
  let σ := IsAlgClosed.lift (R := ℚ) (S := field q) (M := ℂ)
  let η := IsCyclotomicExtension.zeta q ℤ (O q)
  have hη : IsPrimitiveRoot η q := IsCyclotomicExtension.zeta_spec ..
  have hxq : x^q=1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    change (η^i.val)^q=1
    rw [← pow_mul,Nat.mul_comm,pow_mul,hη.pow_eq_one,one_pow]
  have hσ : (σ (inc q x))^q=1 := by rw [←map_pow,←map_pow,hxq,map_one,map_one]
  have hn := Complex.norm_eq_one_of_pow_eq_one hσ (NeZero.ne q)
  have he : inc q x*bar q (inc q x)=1 := by
    apply σ.injective
    change σ (inc q x*bar q (inc q x))=σ 1
    rw [map_mul,embed_bar,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    simp
  rw [he]
  simpa [trace,degree] using Algebra.trace_algebraMap (R := ℚ) (S := field q) (1:ℚ)

/-- If `K ≥ √φ(q)`, every `q`-th root of unity `x` in `𝒪` has `Tr(x x̄) ≤ K²`. -/
theorem rootAlphabet_trace_cap {K : ℝ} (hK : Real.sqrt (q.totient:ℝ) ≤ K)
    (x : O q) (hx : x ∈ rootAlphabet q) :
    ((trace q (inc q x * bar q (inc q x)):ℚ):ℝ) ≤ K^2 := by
  rw [rootAlphabet_trace q x hx,Rat.cast_natCast]
  have hn : (0:ℝ) ≤ q.totient := Nat.cast_nonneg _
  calc _ = (Real.sqrt (q.totient:ℝ))^2 := (Real.sq_sqrt hn).symm
       _ ≤ K^2 := by gcongr

/-- `BH(2, 2)` has at least two elements, so `log max(1, BH(2, 2)) > 0`. -/
theorem logCount_butsonHadamardMatricesEntrywise_two_pos :
    0 < logCount ((butsonHadamardMatricesEntrywise 2 2).ncard) := by
  classical
  let a : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if i=1 ∧ j=1 then -1 else 1
  let b : Matrix (Fin 2) (Fin 2) ℂ := fun i j => -a i j
  have ha : a ∈ butsonHadamardMatricesEntrywise 2 2 := by
    constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [a,Fin.sum_univ_two]
  have hb : b ∈ butsonHadamardMatricesEntrywise 2 2 := by
    constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [a,b,Fin.sum_univ_two]
  have hab : a≠b := by intro h; have e := congrFun (congrFun h 0) 0; norm_num [a,b] at e
  let S : Finset ℂ := {1,-1}
  let c (X : Matrix (Fin 2) (Fin 2) (S : Set ℂ)) : Matrix (Fin 2) (Fin 2) ℂ :=
    fun i j => X i j
  have hf : (butsonHadamardMatricesEntrywise 2 2).Finite := by
    apply (Set.finite_range c).subset
    intro X hX
    refine ⟨fun i j => ⟨X i j,?_⟩,rfl⟩
    simpa [S] using (sq_eq_one_iff.mp (hX.1 i j))
  have hm := (Set.one_lt_ncard_iff hf).mpr ⟨a,b,ha,hb,hab⟩
  have hn : (1:ℝ) < (butsonHadamardMatricesEntrywise 2 2).ncard := by exact_mod_cast hm
  exact Real.log_pos (lt_of_lt_of_le hn (le_max_right _ _))

end HadamardCount.Counting.Cyclotomic
