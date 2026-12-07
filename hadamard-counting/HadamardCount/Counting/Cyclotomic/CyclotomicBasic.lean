/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Counting
public import HadamardCount.Counting.CountingRealizations
public import HadamardCount.Counting.Cyclotomic.GramTrace

/-!
# Theorem 3.4 in the cyclotomic field

Theorem 3.4 with the Gram condition computed in `ℚ(ζ_q)` through its conjugation `bar`:
`Hermitian`, the realizations `cyclotomicRealizationsInField` and the Butson Hadamard
matrices `butsonHadamardMatricesEntrywise`, with orthogonality written entry by entry, and
the statement `CyclotomicBound`. The proof of `CyclotomicBound` embeds `𝒪 = ℤ[ζ_q]` into an
integer lattice so that dot products are `D₀²` times the trace form and applies the second
bound of Theorem 3.1 (`cyclotomic_rate_of_perRow`); the Butson bound embeds `BH(n, q)` into
the realizations of `n I` over `𝒪` (`butson_rate_of_cyclotomic`).
`cyclotomicBound_iff_butsonCyclotomicBound` in
`HadamardCount.Counting.Cyclotomic.ComplexEmbedding` carries `CyclotomicBound` to the
statement of Theorem 3.4.
-/

public section

open scoped BigOperators ComplexConjugate HadamardCount.Counting.Cyclotomic
noncomputable section
namespace HadamardCount.Counting
namespace Cyclotomic
variable (q : ℕ) [NeZero q]

/-- `G` is Hermitian: `G i j` is the conjugate of `G j i` for all `i`, `j`. -/
@[expose]
def Hermitian {t : ℕ} (G : Matrix (Fin t) (Fin t) (O q)) : Prop :=
  ∀ i j, inc q (G i j) = bar q (inc q (G j i))

/-- The realizations of `G` over `𝒪`: matrices `A` with entries in `𝒪` and
`∑_c A i c · conj(A k c) = G i k` in `ℚ(ζ_q)` for all `i`, `k`. -/
@[expose]
def cyclotomicRealizationsInField {t n : ℕ} (G : Matrix (Fin t) (Fin t) (O q)) :
    Set (Matrix (Fin t) (Fin n) (O q)) :=
  {A | ∀ i k, ∑ c, inc q (A i c) * bar q (inc q (A k c)) = inc q (G i k)}

/-- The Butson Hadamard matrices `BH(n, q)`: complex `n × n` matrices whose entries are `q`-th
roots of unity, with `∑_c A i c · conj(A k c) = n` for `i = k` and `0` otherwise. -/
@[expose]
def butsonHadamardMatricesEntrywise (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | (∀ i j, A i j ^ q = 1) ∧ ∀ i k,
    ∑ c, A i c*conj (A k c) = if i=k then (n:ℂ) else 0}

/-- The first bound of Theorem 3.4 for `q`: for every `K ≥ 1` there is `C > 0` such that, for
every `2 ≤ n`, `1 ≤ t ≤ n` and every Hermitian `G` with `Tr(G i i) ≤ K² n`,
`log max(1, count) ≤ C n² / log(3n)`. -/
@[expose]
def CyclotomicRate : Prop :=
  ∀ (K : ℝ), 1 ≤ K → ∃ C : ℝ, 0 < C ∧
    ∀ n t : ℕ, 2 ≤ n → 1 ≤ t → t ≤ n → ∀ G : Matrix (Fin t) (Fin t) (O q),
    Hermitian q G → (∀ i, ((trace q (inc q (G i i)) : ℚ) : ℝ) ≤ K ^ 2 * (n : ℝ)) →
    logCount ((cyclotomicRealizationsInField q (n := n) G).ncard) ≤
      C * (n : ℝ) ^ 2 / Real.log (3 * (n : ℝ))

/-- The second bound of Theorem 3.4 for `q`: `log max(1, BH(n, q)) ≤ C n² / log(3n)` for
every `n ≥ 2`. -/
@[expose]
def ButsonRate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    logCount ((butsonHadamardMatricesEntrywise q n).ncard) ≤ C*(n:ℝ)^2/Real.log (3*(n:ℝ))

private def spread {s t n : ℕ} (J : O q → Fin s → ℤ) (A : Matrix (Fin t) (Fin n) (O q)) :
    ZMat t (n*s) := fun i k =>
  J (A i ((finProdFinEquiv (m := n) (n := s)).symm k).1)
    ((finProdFinEquiv (m := n) (n := s)).symm k).2

omit [NeZero q] in
private theorem spread_inj {s t n : ℕ} {J : O q → Fin s → ℤ} (hJ : Function.Injective J) :
    Function.Injective (@spread q s t n J) := by
  intro A B h
  ext i j
  apply hJ
  funext k
  have he := congrFun (congrFun h i) (finProdFinEquiv (j,k))
  simpa only [spread,Equiv.symm_apply_apply] using he

private theorem spread_gram {s t n D₀ : ℕ} {J : O q → Fin s → ℤ}
    (hJ : ∀ x y, ∑ j, (J x j:ℚ)*(J y j:ℚ) = (D₀:ℚ)^2*trace q (inc q x*bar q (inc q y)))
    {G : Matrix (Fin t) (Fin t) (O q)}
    {A : Matrix (Fin t) (Fin n) (O q)}
    (hA : A ∈ cyclotomicRealizationsInField q G) (i k : Fin t) :
    ((rowGram (spread q J A) i k:ℤ):ℚ) = (D₀:ℚ)^2*trace q (inc q (G i k)) := by
  classical
  simp only [rowGram,Matrix.mul_apply,Matrix.transpose_apply,Int.cast_sum,Int.cast_mul]
  let f (j : Fin (n*s)) : ℚ := (spread q J A i j : ℚ)*(spread q J A k j : ℚ)
  change (∑ j, f j) = _
  rw [← (finProdFinEquiv (m:=n) (n:=s)).sum_comp f,Fintype.sum_prod_type]
  simp only [f,spread,Equiv.symm_apply_apply,hJ,← Finset.mul_sum,← map_sum,hA i k]

/-- The set of realizations of `G` over `𝒪` is finite, by the four-square embedding into
integer matrices with a fixed Gram. -/
theorem cyclotomicRealizationsInField_finite {t n : ℕ} (G : Matrix (Fin t) (Fin t) (O q)) :
    (cyclotomicRealizationsInField q (n := n) G).Finite := by
  rcases Set.eq_empty_or_nonempty (cyclotomicRealizationsInField q (n := n) G) with h | ⟨A, hA⟩
  · simp [h]
  · obtain ⟨_, _, J, hJi, hJ⟩ := cyclotomic_four_square_embedding q
    refine Set.Finite.of_finite_image
      ((realizations_finite t (n * (4 * q.totient)) (rowGram (spread q J A))).subset ?_)
      (spread_inj q hJi).injOn
    rintro _ ⟨A', hA', rfl⟩
    ext i k
    exact_mod_cast (spread_gram q hJ hA' i k).trans (spread_gram q hJ hA i k).symm

/-- The second bound of Theorem 3.1 gives the first bound of Theorem 3.4. -/
theorem cyclotomic_rate_of_perRow (hs : MultiscalePerRowBound) : CyclotomicRate q := by
  classical
  intro K hK
  obtain ⟨D₀,hd,J,hJi,hJ⟩ := cyclotomic_four_square_embedding q
  let s := 4*q.totient
  have hs0 : 0 < s := Nat.mul_pos (by decide) (Nat.totient_pos.mpr (NeZero.pos q))
  have hD : (1:ℝ) ≤ D₀ := by exact_mod_cast (show 1 ≤ D₀ from hd)
  have hDK : 1 ≤ (D₀:ℝ)*K := one_le_mul_of_one_le_of_one_le hD hK
  obtain ⟨C,hC,hbound⟩ := hs _ hDK
  refine ⟨C*(s:ℝ)^2,mul_pos hC (sq_pos_of_pos (by exact_mod_cast hs0)),?_⟩
  intro n t hn ht htn G _ hdiag
  have hwn : n ≤ n*s := Nat.le_mul_of_pos_right _ hs0
  have hnp : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hnp
  have hlog : 0 < Real.log (3*(n:ℝ)) :=
    Real.log_pos (by nlinarith [show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n from hnp)])
  by_cases hnempty : (cyclotomicRealizationsInField q (n:=n) G).Nonempty
  · obtain ⟨A,hA⟩ := hnempty
    let Z := rowGram (spread q J A)
    have hZ (i k) : ((Z i k:ℤ):ℚ) = (D₀:ℚ)^2 * trace q (inc q (G i k)) :=
      spread_gram q hJ hA i k
    have hc : (cyclotomicRealizationsInField q (n:=n) G).ncard ≤ realizationCount t (n*s) Z := by
      apply Set.ncard_le_ncard_of_injOn (spread q J) _ (spread_inj q hJi).injOn
        (realizations_finite _ _ _)
      intro A' ha'
      change rowGram (spread q J A') = Z
      ext i k
      exact_mod_cast (spread_gram q hJ ha' i k).trans (hZ i k).symm
    have cap : PerRowCap (n*s) Z ((D₀:ℝ)*K) := by
      intro i
      have he : ((Z i i:ℤ):ℝ) = (D₀:ℝ)^2*((trace q (inc q (G i i)):ℚ):ℝ) := by
        exact_mod_cast hZ i i
      rw [he]
      calc
        _ ≤ (D₀:ℝ)^2*(K^2*(n:ℝ)) := mul_le_mul_of_nonneg_left (hdiag i) (sq_nonneg _)
        _ = ((D₀:ℝ)*K)^2*(n:ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hwn) (sq_nonneg _)
    have symm : Z.IsSymm := by change (rowGram (spread q J A)).transpose = _; simp [Z,rowGram,
      Matrix.transpose_mul]
    have hwlog : Real.log (3*(n:ℝ)) ≤ Real.log (3*((n*s:ℕ):ℝ)) := by
      apply Real.log_le_log (by positivity)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hwn) (by norm_num)
    calc
      _ ≤ _ := logCount_mono hc
      _ ≤ _ := hbound (n*s) t (by omega) ht (htn.trans hwn) Z symm cap
      _ ≤ C*((n*s:ℕ):ℝ)^2 / Real.log (3*(n:ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hlog hwlog
      _ = _ := by push_cast; ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hnempty,Set.ncard_empty]
    simpa [logCount] using (show 0 ≤ C*(s:ℝ)^2*(n:ℝ)^2/Real.log (3*(n:ℝ)) by positivity)

/-- The alphabet of `q`-th roots of unity in `𝒪`. -/
@[expose]
def rootAlphabet : Finset (O q) := by
  classical
  exact Finset.univ.image (fun i : Fin q => IsCyclotomicExtension.zeta q ℤ (O q) ^ i.val)

/-- The first bound of Theorem 3.4 gives the second. -/
theorem butson_rate_of_cyclotomic (h : CyclotomicRate q) : ButsonRate q := by
  classical
  let σ := IsAlgClosed.lift (R := ℚ) (S := field q) (M := ℂ)
  let η := IsCyclotomicExtension.zeta q ℤ (O q)
  have hη : IsPrimitiveRoot η q := IsCyclotomicExtension.zeta_spec ..
  let π : O q →+* ℂ := σ.toRingHom.comp (inc q)
  have hπ : Function.Injective π :=
    σ.injective.comp (CyclotomicRing.adjoin_algebra_injective q ℤ ℚ)
  have hβ : IsPrimitiveRoot (π η) q := hη.map_of_injective hπ
  let K : ℝ := q.totient
  have hK : 1 ≤ K := by
    dsimp [K]; exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr (NeZero.pos q))
  have htau (a : ℕ) : trace q (a:field q) = (a:ℚ)*q.totient := by
    simpa [trace,degree,nsmul_eq_mul,mul_comm] using Algebra.trace_algebraMap (R := ℚ) (S :=
      field q) (a:ℚ)
  obtain ⟨C,hC,hr⟩ := h K hK
  refine ⟨C,hC,?_⟩
  intro n hn
  let G : Matrix (Fin n) (Fin n) (O q) := fun i j => if i=j then n else 0
  have hG : Hermitian q G := by
    intro i j; by_cases hij : i=j <;> simp [G, hij, Ne.symm]
  have hdiag (i : Fin n) : ((trace q (inc q (G i i)):ℚ):ℝ) ≤ K^2*(n:ℝ) := by
    simp only [G,ite_true,map_natCast,htau,Rat.cast_mul,Rat.cast_natCast]
    change (n:ℝ)*K ≤ K^2*(n:ℝ)
    have hKK : K ≤ K^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hKK (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  have rootPreimage (z : ℂ) (hz : z ^ q = 1) :
      ∃ x ∈ rootAlphabet q, π x = z := by
    obtain ⟨k,hk,he⟩ := hβ.eq_pow_of_pow_eq_one hz
    refine ⟨η^k,Finset.mem_image.mpr ⟨⟨k,hk⟩,Finset.mem_univ _,rfl⟩,?_⟩
    rw [map_pow]; exact he
  let preimage (z : ℂ) : O q := if hz : z^q=1 then (rootPreimage z hz).choose else 0
  have preimage_spec (z : ℂ) (hz : z^q=1) : preimage z ∈ rootAlphabet q ∧ π (preimage z) = z := by
    simpa only [preimage,dite_eq_left hz] using (rootPreimage z hz).choose_spec
  let L (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) (O q) := fun i j => preimage (A i j)
  have maps (A) (hA : A ∈ butsonHadamardMatricesEntrywise q n) :
      L A ∈ cyclotomicRealizationsInField q G := by
    intro i k
    apply σ.injective
    change σ (∑ c, inc q (L A i c)*bar q (inc q (L A k c))) = σ (inc q (G i k))
    simp only [map_sum,map_mul,embed_bar]
    change (∑ c, π (preimage (A i c))*conj (π (preimage (A k c)))) = π (G i k)
    simp only [(fun j c => (preimage_spec _ (hA.1 j c)).2),hA.2 i k]
    by_cases hik : i=k <;> simp [G,hik]
  have inj : (butsonHadamardMatricesEntrywise q n).InjOn L := by
    intro A ha B hb he
    ext i j
    have he' : π (L A i j) = π (L B i j) := congrArg π (congrFun (congrFun he i) j)
    simpa only [L,(preimage_spec _ (ha.1 i j)).2,(preimage_spec _ (hb.1 i j)).2] using he'
  exact (logCount_mono (Set.ncard_le_ncard_of_injOn L maps inj
    (cyclotomicRealizationsInField_finite q G))).trans
    (hr n n hn (by omega) le_rfl G hG hdiag)
end Cyclotomic

/-- Theorem 3.4 in terms of the trace form and the conjugation of `ℚ(ζ_q)`: the first bound
for every `q ≥ 1` and the second for every `q ≥ 2`. -/
@[expose]
def CyclotomicBound : Prop :=
  (∀ q : ℕ, [NeZero q] → Cyclotomic.CyclotomicRate q) ∧
  (∀ q : ℕ, 2 ≤ q → Cyclotomic.ButsonRate q)

/-- The second bound of Theorem 3.1 gives `CyclotomicBound`. -/
theorem cyclotomicBound_of_perRow (hs : MultiscalePerRowBound) : CyclotomicBound :=
  ⟨fun q _ => Cyclotomic.cyclotomic_rate_of_perRow q hs,
    fun q hq => by
      let _ : NeZero q := ⟨by omega⟩
      exact Cyclotomic.butson_rate_of_cyclotomic q (Cyclotomic.cyclotomic_rate_of_perRow q hs)⟩

end HadamardCount.Counting
