module

public import ADGrowth
public import ADMixLower

public section
noncomputable section

namespace ApproximateDuality

/-! # Conditioning on a return

Section 3 of the paper, from the difference laws to the upper estimate of Theorem 1.4.
Independent differences `X_j - X_j'` are conditioned to sum to zero (`returnLaw`); the return
probability is the collision probability of the sum (`returnMass_difference`).

* Equation `low`: `recordEntropy_blockSum_eq` proves `H(R) = d - D(R‖P) - D(R‖Q)` for each
  block sum, and `mean_recordEntropy_form_le` bounds the parameter `h` of Theorem 2.1 for the
  returned tuple by `(q - 1)d`.
* Record cost: `record_cost` and `collision_le_record_of_subset` show that any deterministic
  record fixing cosets of some entries costs at least the quotient collision entropies, less
  `d`.
* Equation `rect` follows from Theorem 2.1 (`rect_of_compression`), and averaging at `η = 1`
  gives the existence inequality of Theorem 1.4 (`mixing_exists_of_compression`).

All logarithms are in bits. -/

open scoped BigOperators
open Classical

/-! ## Gibbs' inequality -/

/-- The pointwise form of Gibbs' inequality, from `log x ≤ x - 1`. -/
theorem mul_bits_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b) :
    a * bits b - a * bits a ≤ (b - a) / Real.log 2 := by
  rcases ha.eq_or_lt with h | h
  · subst h
    simpa using div_nonneg hb log_two_pos'.le
  · have hb' := hab h
    have h1 : Real.log b - Real.log a ≤ b / a - 1 := by
      rw [← Real.log_div hb'.ne' h.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hb' h)
    have key : a * (Real.log b - Real.log a) ≤ b - a := by
      calc a * (Real.log b - Real.log a) ≤ a * (b / a - 1) :=
            mul_le_mul_of_nonneg_left h1 h.le
        _ = b - a := by field_simp
    have hrw : a * bits b - a * bits a = a * (Real.log b - Real.log a) / Real.log 2 := by
      unfold bits
      ring
    rw [hrw]
    exact div_le_div_of_nonneg_right key log_two_pos'.le

/-- Gibbs' inequality: Shannon entropy is at most the cross entropy against any
subprobability vector that is positive on the support. -/
theorem shannon_le_cross {Y : Type} [Fintype Y] (P Q : Y → ℝ) (hP : ∀ y, 0 ≤ P y)
    (hQ : ∀ y, 0 ≤ Q y) (hsum : ∑ y, Q y ≤ ∑ y, P y) (hpos : ∀ y, 0 < P y → 0 < Q y) :
    -∑ y, P y * bits (P y) ≤ -∑ y, P y * bits (Q y) := by
  have h1 : ∑ y, (P y * bits (Q y) - P y * bits (P y)) ≤
      ∑ y, (Q y - P y) / Real.log 2 :=
    Finset.sum_le_sum fun y _ => mul_bits_sub_le (hP y) (hQ y) (hpos y)
  have h2 : ∑ y, (Q y - P y) / Real.log 2 = (∑ y, Q y - ∑ y, P y) / Real.log 2 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
  have h3 : (∑ y, Q y - ∑ y, P y) / Real.log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) log_two_pos'.le
  rw [Finset.sum_sub_distrib] at h1
  linarith

/-! ## Image laws and record entropy -/

/-- Mass of the image of the law `p` under `f`. -/
def pushMass {I Y : Type} [Fintype I] (p : Law I) (f : I → Y) (y : Y) : ℝ :=
  ∑ x, if f x = y then p.mass x else 0

/-- Image masses are nonnegative. -/
theorem pushMass_nonneg {I Y : Type} [Fintype I] (p : Law I) (f : I → Y) (y : Y) :
    0 ≤ pushMass p f y :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> simp [p.nonneg x]

/-- Change of variables: an expectation of `g ∘ f` is an expectation under the image law. -/
theorem sum_mul_comp {I Y : Type} [Fintype I] [Fintype Y] (p : Law I) (f : I → Y)
    (g : Y → ℝ) : ∑ x, p.mass x * g (f x) = ∑ y, pushMass p f y * g y := by
  simp only [pushMass, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- Image laws have total mass one. -/
theorem sum_pushMass {I Y : Type} [Fintype I] [Fintype Y] (p : Law I) (f : I → Y) :
    ∑ y, pushMass p f y = 1 := by
  have h := sum_mul_comp p f (fun _ => 1)
  simp only [mul_one] at h
  rw [← h, p.total]

/-- The class of `x` under the kernel relation of `f` has the image mass of `f x`. -/
theorem classMass_comp {I Y : Type} [Fintype I] (p : Law I) (f : I → Y) (x : I) :
    (∑ y, if f x = f y then p.mass y else 0) = pushMass p f (f x) :=
  Finset.sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl

/-- Record entropy of the kernel relation of `f` is the Shannon entropy of the image law. -/
theorem recordEntropy_comp {I Y : Type} [Fintype I] [Fintype Y] (p : Law I) (f : I → Y) :
    recordEntropy p (fun x y => f x = f y) = -∑ y, pushMass p f y * bits (pushMass p f y) := by
  unfold recordEntropy
  simp only [classMass_comp]
  rw [sum_mul_comp p f (fun y => bits (pushMass p f y))]

/-- Record entropy written as an expectation of the log image mass. -/
theorem recordEntropy_comp' {I Y : Type} [Fintype I] (p : Law I) (f : I → Y) :
    recordEntropy p (fun x y => f x = f y) = -∑ x, p.mass x * bits (pushMass p f (f x)) := by
  unfold recordEntropy
  simp only [classMass_comp]

/-- Gibbs' inequality for a function of a sample: its entropy is at most the expected
negative log of any subprobability vector that is positive on its image law. -/
theorem recordEntropy_le_cross {I Y : Type} [Fintype I] [Fintype Y] (p : Law I) (f : I → Y)
    (Q : Y → ℝ) (hQ : ∀ y, 0 ≤ Q y) (hsum : ∑ y, Q y ≤ 1)
    (hpos : ∀ y, 0 < pushMass p f y → 0 < Q y) :
    recordEntropy p (fun x y => f x = f y) ≤ -∑ x, p.mass x * bits (Q (f x)) := by
  rw [recordEntropy_comp, sum_mul_comp p f (fun y => bits (Q y))]
  exact shannon_le_cross _ _ (pushMass_nonneg p f) hQ (by rw [sum_pushMass]; exact hsum) hpos

/-- The class of a sample has at least the mass of the sample under a reflexive relation. -/
theorem le_classMass {I : Type} [Fintype I] (p : Law I) (rel : I → I → Prop) (x : I)
    (hx : rel x x) : p.mass x ≤ ∑ y, if rel x y then p.mass y else 0 := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun y => if rel x y then p.mass y else 0)
    (fun y _ => by split_ifs <;> simp [p.nonneg y]) (Finset.mem_univ x)
  simpa [hx] using h

/-- A sample has at most the image mass of its own image. -/
theorem mass_le_pushMass {I Y : Type} [Fintype I] (p : Law I) (f : I → Y) (x : I) :
    p.mass x ≤ pushMass p f (f x) := by
  rw [← classMass_comp]
  exact le_classMass p (fun x y => f x = f y) x rfl

/-- Data processing: a coarser reflexive record has no larger entropy. -/
theorem recordEntropy_mono {I : Type} [Fintype I] (p : Law I) (rel rel' : I → I → Prop)
    (hsub : ∀ x y, rel' x y → rel x y) (hrefl : ∀ x, rel' x x) :
    recordEntropy p rel ≤ recordEntropy p rel' := by
  unfold recordEntropy
  refine neg_le_neg (Finset.sum_le_sum fun x _ => ?_)
  rcases (p.nonneg x).eq_or_lt with h | h
  · simp [← h]
  · refine mul_le_mul_of_nonneg_left (bits_le_bits (lt_of_lt_of_le h
      (le_classMass p rel' x (hrefl x))) ?_) h.le
    exact Finset.sum_le_sum fun y _ => by
      by_cases h1 : rel' x y
      · simp [h1, hsub x y h1]
      · by_cases h2 : rel x y <;> simp [h1, h2, p.nonneg y]

/-- The trivial record has entropy zero. -/
theorem recordEntropy_of_forall {I : Type} [Fintype I] (p : Law I) (rel : I → I → Prop)
    (h : ∀ x y, rel x y) : recordEntropy p rel = 0 := by
  unfold recordEntropy
  simp [h, p.total, bits_one]

/-- Subadditivity of Shannon entropy: recording a tuple of functions costs at most the
sum of recording each separately. -/
theorem recordEntropy_pi_le {I κ Y : Type} [Fintype I] [Fintype κ] [Fintype Y] (p : Law I)
    (f : I → κ → Y) :
    recordEntropy p (fun x y => f x = f y) ≤
      ∑ a, recordEntropy p (fun x y => f x a = f y a) := by
  set M : κ → Y → ℝ := fun a => pushMass p (fun x => f x a) with hM
  have hle : ∀ v : κ → Y, ∀ a, pushMass p f v ≤ M a (v a) := fun v a =>
    Finset.sum_le_sum fun x _ => by
      by_cases h1 : f x = v
      · simp [h1]
      · by_cases h2 : f x a = v a <;> simp [h1, h2, p.nonneg x]
  have hself : ∀ x a, p.mass x ≤ M a (f x a) := fun x a =>
    mass_le_pushMass p (fun x => f x a) x
  have hQsum : ∑ v : κ → Y, ∏ a, M a (v a) = 1 := by
    rw [← Fintype.prod_sum (fun a y => M a y)]
    simp [hM, sum_pushMass]
  have key := recordEntropy_le_cross p f (fun v => ∏ a, M a (v a))
    (fun v => Finset.prod_nonneg fun a _ => pushMass_nonneg _ _ _) hQsum.le
    (fun v hv => Finset.prod_pos fun a _ => lt_of_lt_of_le hv (hle v a))
  refine key.trans (le_of_eq ?_)
  have hterm : ∀ x, p.mass x * bits (∏ a, M a (f x a)) =
      ∑ a, p.mass x * bits (M a (f x a)) := fun x => by
    rcases (p.nonneg x).eq_or_lt with h | h
    · simp [← h]
    · rw [bits_prod _ fun a => (lt_of_lt_of_le h (hself x a)).ne', Finset.mul_sum]
  simp only [hterm]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [recordEntropy_comp' p (fun x => f x a)]

/-! ## Product laws and independent blocks -/

/-- Mass of the product of the laws `μ i` at a tuple. -/
def productMass {ι G : Type} [Fintype ι] [Fintype G] (μ : ι → Law G) (z : ι → G) : ℝ :=
  ∏ i, (μ i).mass (z i)

/-- Product masses are nonnegative. -/
theorem productMass_nonneg {ι G : Type} [Fintype ι] [Fintype G] (μ : ι → Law G)
    (z : ι → G) : 0 ≤ productMass μ z :=
  Finset.prod_nonneg fun i _ => (μ i).nonneg _

/-- The product of laws has total mass one. -/
theorem sum_productMass {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G]
    (μ : ι → Law G) : ∑ z, productMass μ z = 1 := by
  unfold productMass
  rw [← Fintype.prod_sum (fun i y => (μ i).mass y)]
  simp [Law.total]

/-- The product law of independent draws. -/
def productLaw {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G] (μ : ι → Law G) :
    Law (ι → G) where
  mass := productMass μ
  nonneg := productMass_nonneg μ
  total := sum_productMass μ

/-- The mass of the product law. -/
theorem productLaw_mass {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G]
    (μ : ι → Law G) (z : ι → G) : (productLaw μ).mass z = productMass μ z := by
  unfold productLaw
  rfl

/-- Mass of a box: under the product law, restricting the entries indexed by `S` to fixed
cosets of `B` has probability equal to the product of those coset masses. -/
theorem sum_productMass_box {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G]
    [AddCommGroup G] (μ : ι → Law G) (B : AddSubgroup G) (S : ι → Prop) (z : ι → G) :
    (∑ w, if ∀ i, S i → z i - w i ∈ B then productMass μ w else 0) =
      ∏ i, if S i then cosetMass (μ i) B (z i) else 1 := by
  have hrow : ∀ i, (if S i then cosetMass (μ i) B (z i) else 1) =
      ∑ y, if S i → y - z i ∈ B then (μ i).mass y else 0 := fun i => by
    by_cases hS : S i
    · simp [hS, cosetMass]
    · simp [hS, (μ i).total]
  simp only [hrow]
  unfold productMass
  rw [Fintype.prod_sum (fun i y => if S i → y - z i ∈ B then (μ i).mass y else 0)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_imp_iff, sub_mem_comm_iff (H := B)]

/-- Sum of the entries of a tuple at the indices satisfying `A`. -/
@[expose] def blockSum {ι G : Type} [Fintype ι] [AddCommGroup G] (A : ι → Prop) (z : ι → G) : G :=
  ∑ i, if A i then z i else 0

/-- A block sum and the complementary block sum add up to the total sum. -/
theorem blockSum_add_compl {ι G : Type} [Fintype ι] [AddCommGroup G] (A : ι → Prop)
    (z : ι → G) : blockSum A z + blockSum (fun i => ¬ A i) z = ∑ i, z i := by
  unfold blockSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : A i <;> simp [h]

/-- Take the entries of `u` at indices satisfying `A` and those of `v` elsewhere. -/
def mixTuple {ι G : Type} (A : ι → Prop) (u v : ι → G) : ι → G :=
  fun i => if A i then u i else v i

/-- Exchanging the blocks of two tuples twice gives back the pair. -/
theorem mixTuple_involutive {ι G : Type} (A : ι → Prop) :
    Function.Involutive
      (fun w : (ι → G) × (ι → G) => (mixTuple A w.1 w.2, mixTuple A w.2 w.1)) :=
  fun w => by
    ext i <;> by_cases h : A i <;> simp [mixTuple, h]

/-- Exchanging blocks preserves the product of two product masses. -/
theorem productMass_mixTuple {ι G : Type} [Fintype ι] [Fintype G] (μ : ι → Law G)
    (A : ι → Prop) (u v : ι → G) :
    productMass μ (mixTuple A u v) * productMass μ (mixTuple A v u) =
      productMass μ u * productMass μ v := by
  unfold productMass
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : A i <;> simp [mixTuple, h, mul_comm]

/-- The block sum of a mixed tuple only sees the first tuple. -/
theorem blockSum_mixTuple {ι G : Type} [Fintype ι] [AddCommGroup G] (A : ι → Prop)
    (u v : ι → G) : blockSum A (mixTuple A u v) = blockSum A u :=
  Finset.sum_congr rfl fun i _ => by by_cases h : A i <;> simp [mixTuple, h]

/-- The complementary block sum of a mixed tuple only sees the second tuple. -/
theorem blockSum_compl_mixTuple {ι G : Type} [Fintype ι] [AddCommGroup G] (A : ι → Prop)
    (u v : ι → G) :
    blockSum (fun i => ¬ A i) (mixTuple A u v) = blockSum (fun i => ¬ A i) v :=
  Finset.sum_congr rfl fun i _ => by by_cases h : A i <;> simp [mixTuple, h]

/-- Independence of disjoint blocks under a product law: a function of one block sum and a
function of the complementary block sum are uncorrelated. -/
theorem productMass_block_indep {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G]
    [AddCommGroup G] (μ : ι → Law G) (A : ι → Prop) (φ ψ : G → ℝ) :
    ∑ z, productMass μ z * (φ (blockSum A z) * ψ (blockSum (fun i => ¬ A i) z)) =
      (∑ z, productMass μ z * φ (blockSum A z)) *
        ∑ z, productMass μ z * ψ (blockSum (fun i => ¬ A i) z) := by
  set Ac : ι → Prop := fun i => ¬ A i with hAc
  set σ := Function.Involutive.toPerm _ (mixTuple_involutive (G := G) A) with hσ
  set g : (ι → G) × (ι → G) → ℝ := fun w =>
    (productMass μ w.1 * φ (blockSum A w.1)) * (productMass μ w.2 * ψ (blockSum Ac w.2))
    with hg
  have h1 : (∑ z, productMass μ z * φ (blockSum A z)) *
      ∑ z, productMass μ z * ψ (blockSum Ac z) = ∑ w, g w := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  have h2 : ∀ w, g (σ w) =
      productMass μ w.1 * (φ (blockSum A w.1) * ψ (blockSum Ac w.1)) * productMass μ w.2 := by
    intro w
    simp only [hg, hσ, Function.Involutive.coe_toPerm, hAc, blockSum_mixTuple,
      blockSum_compl_mixTuple]
    have := productMass_mixTuple μ A w.1 w.2
    linear_combination (φ (blockSum A w.1) * ψ (blockSum (fun i => ¬ A i) w.1)) * this
  have h3 : ∑ w : (ι → G) × (ι → G),
      productMass μ w.1 * (φ (blockSum A w.1) * ψ (blockSum Ac w.1)) * productMass μ w.2 =
      (∑ z, productMass μ z * (φ (blockSum A z) * ψ (blockSum Ac z))) *
        ∑ z, productMass μ z := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [h1, ← Equiv.sum_comp σ g, Finset.sum_congr rfl fun w _ => h2 w, h3, sum_productMass,
    mul_one]

/-! ## Difference laws and the return -/

/-- The law `μ` of the difference `X - X'` of two independent draws with law `p`. -/
def differenceLaw {G : Type} [Fintype G] [AddCommGroup G] (p : Law G) : Law G where
  mass z := ∑ x, p.mass x * p.mass (x - z)
  nonneg z := Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (p.nonneg _)
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have h : ∀ x, ∑ z, p.mass (x - z) = 1 := fun x => by
      rw [← p.total]
      exact Equiv.sum_comp (Equiv.subLeft x) p.mass
    simp [h, p.total]

/-- The mass of the difference law. -/
theorem differenceLaw_mass {G : Type} [Fintype G] [AddCommGroup G] (p : Law G) (z : G) :
    (differenceLaw p).mass z = ∑ x, p.mass x * p.mass (x - z) := by
  unfold differenceLaw
  rfl

/-- The probability that independent draws from the laws `μ i` sum to zero. -/
def returnMass {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G] [AddCommGroup G]
    (μ : ι → Law G) : ℝ :=
  ∑ z, if ∑ i, z i = 0 then productMass μ z else 0

/-- The return probability is at most one. -/
theorem returnMass_le_one {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G]
    [AddCommGroup G] (μ : ι → Law G) : returnMass μ ≤ 1 := by
  rw [← sum_productMass μ]
  exact Finset.sum_le_sum fun z _ => by split_ifs <;> simp [productMass_nonneg]

/-- The law of independent draws from the laws `μ i` conditioned to sum to zero. -/
def returnLaw {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G] [AddCommGroup G]
    (μ : ι → Law G) (h : 0 < returnMass μ) : Law (ι → G) where
  mass z := (if ∑ i, z i = 0 then productMass μ z else 0) / returnMass μ
  nonneg z := div_nonneg (by split_ifs <;> simp [productMass_nonneg]) h.le
  total := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ h.ne'

/-- The mass of the return law. -/
theorem returnLaw_mass {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G] [AddCommGroup G]
    (μ : ι → Law G) (h : 0 < returnMass μ) (z : ι → G) :
    (returnLaw μ h).mass z = (if ∑ i, z i = 0 then productMass μ z else 0) / returnMass μ := by
  unfold returnLaw
  rfl

/-- Independent differences return to zero with positive probability. -/
theorem returnMass_difference_pos {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G]
    [AddCommGroup G] (p : ι → Law G) : 0 < returnMass (fun i => differenceLaw (p i)) := by
  have h0 : 0 < productMass (fun i => differenceLaw (p i)) 0 :=
    Finset.prod_pos fun i _ => by
      simpa [differenceLaw_mass, sq] using sum_sq_mass_pos (p i)
  refine lt_of_lt_of_le h0 ?_
  have := Finset.single_le_sum (s := Finset.univ)
    (f := fun z : ι → G => if ∑ i, z i = 0 then productMass (fun i => differenceLaw (p i)) z
      else 0) (fun z _ => by split_ifs <;> simp [productMass_nonneg]) (Finset.mem_univ 0)
  unfold returnMass
  simpa using this

/-- The return probability of independent differences is the collision probability of the sum:
`(μ_1 * ⋯ * μ_t)(0) = ∑_z P(X_1 + ⋯ + X_t = z)^2`. -/
theorem returnMass_difference {G : Type} [Fintype G] [AddCommGroup G] (t : ℕ)
    (p : Fin t → Law G) :
    returnMass (fun i => differenceLaw (p i)) = ∑ z, (sumMass p z) ^ 2 := by
  have hsum : ∀ z, sumMass p z = pushMass (productLaw p) (fun xs => ∑ i, xs i) z :=
    fun z => rfl
  have hR : ∑ z, (sumMass p z) ^ 2 =
      ∑ xs, productMass p xs * pushMass (productLaw p) (fun xs => ∑ i, xs i) (∑ i, xs i) := by
    simp only [hsum, sq]
    exact (sum_mul_comp (productLaw p) (fun xs => ∑ i, xs i) _).symm
  have hprod : ∀ z : Fin t → G, productMass (fun i => differenceLaw (p i)) z =
      ∑ xs, productMass p xs * productMass p (xs - z) := fun z => by
    unfold productMass
    simp only [differenceLaw_mass]
    rw [Fintype.prod_sum (fun i x => (p i).mass x * (p i).mass (x - z i))]
    refine Finset.sum_congr rfl fun xs _ => ?_
    rw [Finset.prod_mul_distrib]
    rfl
  have hinner : ∀ xs : Fin t → G,
      (∑ z : Fin t → G, if ∑ i, z i = 0 then productMass p (xs - z) else 0) =
        pushMass (productLaw p) (fun xs => ∑ i, xs i) (∑ i, xs i) := fun xs => by
    rw [← Equiv.sum_comp (Equiv.subLeft xs)]
    unfold pushMass
    refine Finset.sum_congr rfl fun ys _ => ?_
    have hs : ∑ i, (Equiv.subLeft xs ys) i = ∑ i, xs i - ∑ i, ys i := by
      simp [Equiv.subLeft, Finset.sum_sub_distrib]
    have hx : xs - Equiv.subLeft xs ys = ys := by
      simp [Equiv.subLeft]
    rw [hs, hx, sub_eq_zero, productLaw_mass]
    exact if_congr eq_comm rfl rfl
  rw [hR]
  unfold returnMass
  simp only [hprod]
  calc (∑ z : Fin t → G,
        if ∑ i, z i = 0 then ∑ xs, productMass p xs * productMass p (xs - z) else 0)
      = ∑ z : Fin t → G, ∑ xs,
          productMass p xs * (if ∑ i, z i = 0 then productMass p (xs - z) else 0) :=
        Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
    _ = ∑ xs, productMass p xs *
          ∑ z : Fin t → G, (if ∑ i, z i = 0 then productMass p (xs - z) else 0) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = _ := by simp only [hinner]

/-! ## Low entropy of linear forms after a return (equation `low`) -/

/-- The law of a block sum after the return is `R(x) = P(x) Q(-x) / P(return)`, where `P`
and `Q` are the original laws of the block sum and of the complementary block sum. -/
theorem pushMass_returnLaw_blockSum {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G]
    [AddCommGroup G] (μ : ι → Law G) (h : 0 < returnMass μ) (A : ι → Prop) (x : G) :
    pushMass (returnLaw μ h) (blockSum A) x =
      pushMass (productLaw μ) (blockSum A) x *
        pushMass (productLaw μ) (blockSum (fun i => ¬ A i)) (-x) / returnMass μ := by
  have hind := productMass_block_indep μ A (fun s => if s = x then 1 else 0)
    (fun s => if s = -x then 1 else 0)
  have hP : ∀ y, pushMass (productLaw μ) (blockSum A) y =
      ∑ z, productMass μ z * (if blockSum A z = y then 1 else 0) := fun y =>
    Finset.sum_congr rfl fun z _ => by split_ifs <;> simp [productLaw_mass]
  have hQ : ∀ y, pushMass (productLaw μ) (blockSum (fun i => ¬ A i)) y =
      ∑ z, productMass μ z * (if blockSum (fun i => ¬ A i) z = y then 1 else 0) := fun y =>
    Finset.sum_congr rfl fun z _ => by split_ifs <;> simp [productLaw_mass]
  rw [hP, hQ, ← hind, div_eq_mul_inv, Finset.sum_mul]
  unfold pushMass
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [returnLaw_mass, div_eq_mul_inv]
  have hsum := blockSum_add_compl A z
  by_cases h1 : blockSum A z = x
  · by_cases h2 : blockSum (fun i => ¬ A i) z = -x
    · have h3 : ∑ i, z i = 0 := by rw [← hsum, h1, h2, add_neg_cancel]
      simp [h1, h2, h3]
    · have h3 : ¬ ∑ i, z i = 0 := fun h3 => h2 (by
        rw [← hsum, h1] at h3
        exact eq_neg_of_add_eq_zero_right h3)
      simp [h1, h2, h3]
  · simp [h1]

/-- Relative entropy `D(P‖Q) = ∑_y P(y) log(P(y)/Q(y))` in bits, for vectors on a finite
set. -/
def divergence {Y : Type} [Fintype Y] (P Q : Y → ℝ) : ℝ :=
  ∑ y, P y * (bits (P y) - bits (Q y))

/-- Relative entropy against a subprobability vector that is positive on the support is
nonnegative (Gibbs' inequality). -/
theorem divergence_nonneg {Y : Type} [Fintype Y] (P Q : Y → ℝ) (hP : ∀ y, 0 ≤ P y)
    (hQ : ∀ y, 0 ≤ Q y) (hsum : ∑ y, Q y ≤ ∑ y, P y) (hpos : ∀ y, 0 < P y → 0 < Q y) :
    0 ≤ divergence P Q := by
  have := shannon_le_cross P Q hP hQ hsum hpos
  unfold divergence
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Equation `low` for one block, as printed. Condition independent draws to sum to zero at
cost `d = -log P(return)`. Let `R` be the conditioned law of a block sum, and `P, Q` the
original laws of the block sum and of minus the complementary block sum. Then
`H(R) = d - D(R‖P) - D(R‖Q)`. -/
theorem recordEntropy_blockSum_eq {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G]
    [AddCommGroup G] (μ : ι → Law G) (h : 0 < returnMass μ) (A : ι → Prop) :
    recordEntropy (returnLaw μ h) (fun x y => blockSum A x = blockSum A y) =
      -bits (returnMass μ)
        - divergence (pushMass (returnLaw μ h) (blockSum A))
            (pushMass (productLaw μ) (blockSum A))
        - divergence (pushMass (returnLaw μ h) (blockSum A))
            (fun x => pushMass (productLaw μ) (blockSum (fun i => ¬ A i)) (-x)) := by
  set ρ := returnMass μ with hρ
  set R : G → ℝ := pushMass (returnLaw μ h) (blockSum A) with hRdef
  set P : G → ℝ := pushMass (productLaw μ) (blockSum A) with hP
  set Q : G → ℝ := fun x => pushMass (productLaw μ) (blockSum (fun i => ¬ A i)) (-x) with hQ
  have hR : ∀ x, R x = P x * Q x / ρ := fun x => pushMass_returnLaw_blockSum μ h A x
  have hterm : ∀ x, R x * bits (R x) =
      R x * bits ρ + R x * (bits (R x) - bits (P x)) + R x * (bits (R x) - bits (Q x)) :=
    fun x => by
    rcases (pushMass_nonneg (returnLaw μ h) (blockSum A) x).eq_or_lt with h0 | h0
    · rw [← hRdef] at h0
      simp [← h0]
    · rw [← hRdef] at h0
      have hpq : P x * Q x = ρ * R x := by
        rw [hR]
        field_simp
      have hpq0 : 0 < P x * Q x := by
        rw [hpq]
        exact mul_pos h h0
      have hp : P x ≠ 0 := fun h' => by simp [h'] at hpq0
      have hq : Q x ≠ 0 := fun h' => by simp [h'] at hpq0
      have hbits : bits (P x) + bits (Q x) = bits ρ + bits (R x) := by
        rw [← bits_mul hp hq, hpq, bits_mul h.ne' h0.ne']
      linear_combination (R x) * hbits
  rw [recordEntropy_comp]
  unfold divergence
  rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, sum_pushMass, one_mul]
  ring

/-- Equation `low` for one block: after conditioning independent draws to sum to zero at
cost `d = -log P(return)`, the sum `S` of any block has `H(S) ≤ d`, since the two divergences
in `H(R) = d - D(R‖P) - D(R‖Q)` are nonnegative. -/
theorem recordEntropy_blockSum_le {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G]
    [AddCommGroup G] (μ : ι → Law G) (h : 0 < returnMass μ) (A : ι → Prop) :
    recordEntropy (returnLaw μ h) (fun x y => blockSum A x = blockSum A y) ≤
      -bits (returnMass μ) := by
  set R : G → ℝ := pushMass (returnLaw μ h) (blockSum A) with hRdef
  set P : G → ℝ := pushMass (productLaw μ) (blockSum A) with hP
  set Q : G → ℝ := fun x => pushMass (productLaw μ) (blockSum (fun i => ¬ A i)) (-x) with hQ
  have hR : ∀ x, R x = P x * Q x / returnMass μ := fun x => pushMass_returnLaw_blockSum μ h A x
  have hPnn : ∀ x, 0 ≤ P x := fun x => pushMass_nonneg _ _ _
  have hQnn : ∀ x, 0 ≤ Q x := fun x => pushMass_nonneg _ _ _
  have hPQ : ∀ x, 0 < R x → 0 < P x ∧ 0 < Q x := fun x hx => by
    rw [hR] at hx
    have hpq : 0 < P x * Q x := by
      have := mul_pos hx h
      rwa [div_mul_cancel₀ _ h.ne'] at this
    refine ⟨lt_of_le_of_ne (hPnn x) fun h0 => ?_, lt_of_le_of_ne (hQnn x) fun h0 => ?_⟩
    · rw [← h0, zero_mul] at hpq
      exact lt_irrefl 0 hpq
    · rw [← h0, mul_zero] at hpq
      exact lt_irrefl 0 hpq
  have hRsum : ∑ x, R x = 1 := sum_pushMass _ _
  have hPsum : ∑ x, P x = 1 := sum_pushMass _ _
  have hQsum : ∑ x, Q x = 1 := by
    have := Equiv.sum_comp (Equiv.neg G)
      (pushMass (productLaw μ) (blockSum (fun i => ¬ A i)))
    simp only [Equiv.neg_apply] at this
    rw [hQ, this, sum_pushMass]
  have d1 := divergence_nonneg R P (pushMass_nonneg _ _) hPnn (by rw [hPsum, hRsum])
    fun x hx => (hPQ x hx).1
  have d2 := divergence_nonneg R Q (pushMass_nonneg _ _) hQnn (by rw [hQsum, hRsum])
    fun x hx => (hPQ x hx).2
  rw [recordEntropy_blockSum_eq]
  linarith

/-- A linear form with coefficients in `Fin q` is the weighted sum of its coefficient
blocks. -/
theorem form_eq_sum_blockSum {ι G : Type} [Fintype ι] [AddCommGroup G] (q : ℕ)
    (c : ι → Fin q) (z : ι → G) :
    ∑ i, (c i).val • z i = ∑ a : Fin q, a.val • blockSum (fun i => c i = a) z := by
  unfold blockSum
  simp only [Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- Equation `low`: after a return of cost `d`, a linear form with coefficients in
`{0, …, q-1}` is a function of at most `q - 1` block sums, so its entropy is at most
`(q - 1)d`. -/
theorem recordEntropy_form_le {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G]
    [AddCommGroup G] (μ : ι → Law G) (h : 0 < returnMass μ) (q : ℕ) (hq : 1 ≤ q)
    (c : ι → Fin q) :
    recordEntropy (returnLaw μ h)
        (fun x y => ∑ i, (c i).val • x i = ∑ i, (c i).val • y i) ≤
      ((q : ℝ) - 1) * -bits (returnMass μ) := by
  set ν := returnLaw μ h with hν
  set d := -bits (returnMass μ) with hd
  set Fv : (ι → G) → Fin q → G := fun z a =>
    if a.val = 0 then 0 else blockSum (fun i => c i = a) z with hFv
  have hform : ∀ z, ∑ i, (c i).val • z i = ∑ a : Fin q, a.val • Fv z a := fun z => by
    rw [form_eq_sum_blockSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a.val = 0 <;> simp [hFv, ha]
  have h1 : recordEntropy ν (fun x y => ∑ i, (c i).val • x i = ∑ i, (c i).val • y i) ≤
      recordEntropy ν (fun x y => Fv x = Fv y) :=
    recordEntropy_mono ν _ _ (fun x y hxy => by rw [hform x, hform y, hxy]) fun _ => rfl
  have h3 : ∀ a : Fin q, recordEntropy ν (fun x y => Fv x a = Fv y a) ≤
      if a.val = 0 then 0 else d := fun a => by
    by_cases ha : a.val = 0
    · rw [ite_eq_left ha, recordEntropy_of_forall]
      intro x y
      simp [hFv, ha]
    · rw [ite_eq_right ha]
      have hrel : (fun x y => Fv x a = Fv y a) =
          fun x y => blockSum (fun i => c i = a) x = blockSum (fun i => c i = a) y := by
        funext x y
        simp [hFv, ha]
      rw [hrel]
      exact recordEntropy_blockSum_le μ h _
  have h4 : ∑ a : Fin q, (if a.val = 0 then (0 : ℝ) else d) = ((q : ℝ) - 1) * d := by
    have hterm : ∀ a : Fin q,
        (if a.val = 0 then (0 : ℝ) else d) = d - (if a = ⟨0, hq⟩ then d else 0) := by
      intro a
      by_cases ha : a.val = 0
      · have : a = ⟨0, hq⟩ := Fin.ext ha
        simp [this]
      · have : a ≠ ⟨0, hq⟩ := fun h' => ha (by rw [h'])
        simp [ha, this]
    rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, nsmul_eq_mul]
    ring
  calc recordEntropy ν (fun x y => ∑ i, (c i).val • x i = ∑ i, (c i).val • y i)
      ≤ recordEntropy ν (fun x y => Fv x = Fv y) := h1
    _ ≤ ∑ a, recordEntropy ν (fun x y => Fv x a = Fv y a) := recordEntropy_pi_le ν Fv
    _ ≤ ∑ a : Fin q, (if a.val = 0 then (0 : ℝ) else d) := Finset.sum_le_sum fun a _ => h3 a
    _ = ((q : ℝ) - 1) * d := h4

/-- Equation `low`, averaged: the mean entropy `h` of the linear forms of the returned tuple,
the parameter of Theorem 2.1, satisfies `h ≤ (q - 1)d`. -/
theorem mean_recordEntropy_form_le {G : Type} [Fintype G] [AddCommGroup G] (q t : ℕ)
    (hq : 1 ≤ q) (μ : Fin t → Law G) (h : 0 < returnMass μ) :
    (∑ c : Fin t → Fin q, recordEntropy (returnLaw μ h)
        (fun x y => ∑ i, (c i).val • x i = ∑ i, (c i).val • y i)) / ((q : ℝ) ^ t) ≤
      ((q : ℝ) - 1) * -bits (returnMass μ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) ^ t := pow_pos (by exact_mod_cast hq) t
  rw [div_le_iff₀ hqpos]
  calc (∑ c : Fin t → Fin q, recordEntropy (returnLaw μ h)
        (fun x y => ∑ i, (c i).val • x i = ∑ i, (c i).val • y i))
      ≤ ∑ _c : Fin t → Fin q, ((q : ℝ) - 1) * -bits (returnMass μ) :=
        Finset.sum_le_sum fun c _ => recordEntropy_form_le μ h q hq c
    _ = ((q : ℝ) - 1) * -bits (returnMass μ) * (q : ℝ) ^ t := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_fun, Fintype.card_fin]
        push_cast
        ring

/-! ## Coset masses of difference laws -/

/-- Coset masses are constant on cosets. -/
theorem cosetMass_eq_of_sub_mem {G : Type} [Fintype G] [AddCommGroup G] (p : Law G)
    (B : AddSubgroup G) {u w : G} (h : u - w ∈ B) : cosetMass p B u = cosetMass p B w := by
  unfold cosetMass
  refine Finset.sum_congr rfl fun z _ => if_congr ?_ rfl rfl
  constructor
  · intro hz
    have := B.add_mem hz h
    rwa [show z - u + (u - w) = z - w by abel] at this
  · intro hz
    have := B.sub_mem hz h
    rwa [show z - w - (u - w) = z - u by abel] at this

/-- The coset masses of a difference law are inner products of shifted coset masses:
`μ(x + B) = ∑_u p(u) p(u - x + B)`. -/
theorem cosetMass_differenceLaw {G : Type} [Fintype G] [AddCommGroup G] (p : Law G)
    (B : AddSubgroup G) (x : G) :
    cosetMass (differenceLaw p) B x = ∑ u, p.mass u * cosetMass p B (u - x) := by
  unfold cosetMass
  simp only [differenceLaw_mass]
  calc (∑ y, if y - x ∈ B then ∑ u, p.mass u * p.mass (u - y) else 0)
      = ∑ y, ∑ u, p.mass u * (if y - x ∈ B then p.mass (u - y) else 0) :=
        Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    _ = ∑ u, p.mass u * ∑ y, (if y - x ∈ B then p.mass (u - y) else 0) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = _ := by
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1
        rw [← Equiv.sum_comp (Equiv.subLeft u)]
        refine Finset.sum_congr rfl fun v _ => ?_
        have h1 : u - Equiv.subLeft u v = v := by simp [Equiv.subLeft]
        have h2 : (Equiv.subLeft u v - x ∈ B) ↔ (v - (u - x) ∈ B) := by
          rw [show v - (u - x) = -(Equiv.subLeft u v - x) by simp [Equiv.subLeft]; abel,
            neg_mem_iff]
        rw [h1]
        exact if_congr h2 rfl rfl

/-- Every coset of a subgroup contains as many points as the subgroup. -/
theorem sum_sub_mem_one {G : Type} [Fintype G] [AddCommGroup G] (B : AddSubgroup G) (u : G) :
    (∑ w, if u - w ∈ B then (1 : ℝ) else 0) = ∑ w, if w ∈ B then (1 : ℝ) else 0 := by
  rw [← Equiv.sum_comp (Equiv.subLeft u)]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [Equiv.subLeft]

/-- Weighting a coset-invariant function by coset masses counts each point `|B|` times. -/
theorem sum_cosetMass_mul {G : Type} [Fintype G] [AddCommGroup G] (p : Law G)
    (B : AddSubgroup G) (g : G → ℝ) (hg : ∀ u w, u - w ∈ B → g u = g w) :
    ∑ w, cosetMass p B w * g w =
      (∑ w : G, if w ∈ B then (1 : ℝ) else 0) * ∑ u, p.mass u * g u := by
  unfold cosetMass
  calc ∑ w, (∑ u, if u - w ∈ B then p.mass u else 0) * g w
      = ∑ u, p.mass u * (g u * ∑ w, if u - w ∈ B then (1 : ℝ) else 0) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h : u - w ∈ B
        · simp [h, hg u w h]
        · simp [h]
    _ = _ := by
        simp only [sum_sub_mem_one]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring

/-- A difference law gives its largest coset mass to the subgroup itself, by Cauchy–Schwarz
on the quotient: `μ(x + B) ≤ μ(B) = ∑_u p(u) p(u + B) = 2^{-H₂(q_B X)}`. -/
theorem cosetMass_differenceLaw_le {G : Type} [Fintype G] [AddCommGroup G] (p : Law G)
    (B : AddSubgroup G) (x : G) :
    cosetMass (differenceLaw p) B x ≤ ∑ u, p.mass u * cosetMass p B u := by
  set m := cosetMass p B with hm
  set N : ℝ := ∑ w : G, if w ∈ B then (1 : ℝ) else 0 with hNdef
  have hN : 0 < N := by
    have := Finset.single_le_sum (s := Finset.univ)
      (f := fun w : G => if w ∈ B then (1 : ℝ) else 0)
      (fun w _ => by split_ifs <;> norm_num) (Finset.mem_univ 0)
    simp only [zero_mem, ite_true] at this
    linarith
  rw [cosetMass_differenceLaw]
  have h1 : ∑ w, m w * m (w - x) = N * ∑ u, p.mass u * m (u - x) :=
    sum_cosetMass_mul p B (fun w => m (w - x)) fun u w h =>
      cosetMass_eq_of_sub_mem p B (by rwa [show u - x - (w - x) = u - w by abel])
  have h2 : ∑ w, m w * m w = N * ∑ u, p.mass u * m u :=
    sum_cosetMass_mul p B m fun _ _ h => cosetMass_eq_of_sub_mem p B h
  have h3 : ∑ w, m (w - x) * m (w - x) = ∑ w, m w * m w :=
    Equiv.sum_comp (Equiv.subRight x) (fun w => m w * m w)
  have h4 : ∑ w, m w * m (w - x) ≤ ∑ w, m w * m w := by
    have hpt : ∀ w, 2 * (m w * m (w - x)) ≤ m w * m w + m (w - x) * m (w - x) := fun w => by
      nlinarith [sq_nonneg (m w - m (w - x))]
    have := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hpt w
    rw [Finset.sum_add_distrib, h3, ← Finset.mul_sum] at this
    linarith
  have h5 : N * ∑ u, p.mass u * m (u - x) ≤ N * ∑ u, p.mass u * m u := by
    rw [← h1, ← h2]
    exact h4
  exact le_of_mul_le_mul_left h5 hN

/-! ## The cost of a record (equation `rect`, first inequality) -/

/-- The return law is dominated by the product law divided by the return probability. -/
theorem returnLaw_mass_le {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G]
    [AddCommGroup G] (μ : ι → Law G) (h : 0 < returnMass μ) (w : ι → G) :
    (returnLaw μ h).mass w ≤ productMass μ w / returnMass μ := by
  rw [returnLaw_mass]
  refine div_le_div_of_nonneg_right ?_ h.le
  split_ifs
  · exact le_rfl
  · exact productMass_nonneg μ w

/-- At each record the divergence is at least the negative log of the original product
probability of the required coset restrictions. In mass form: a record class of the returned
tuple that fixes the cosets modulo `B z` of the entries indexed by `S` has return mass at most
the product probability of those cosets divided by the return probability. -/
theorem classMass_record_le_box {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G]
    [AddCommGroup G] (μ : ι → Law G) (h : 0 < returnMass μ) (B : (ι → G) → AddSubgroup G)
    (S : ι → Prop) (rel : (ι → G) → (ι → G) → Prop)
    (hrel : ∀ z w, rel z w → ∀ i, S i → z i - w i ∈ B z) (z : ι → G) :
    (∑ w, if rel z w then (returnLaw μ h).mass w else 0) ≤
      (∏ i, if S i then cosetMass (μ i) (B z) (z i) else 1) / returnMass μ := by
  calc (∑ w, if rel z w then (returnLaw μ h).mass w else 0)
      ≤ ∑ w, (if ∀ i, S i → z i - w i ∈ B z then productMass μ w else 0) / returnMass μ := by
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases h1 : ∀ i, S i → z i - w i ∈ B z
        · rw [ite_eq_left h1]
          split_ifs
          · exact returnLaw_mass_le μ h w
          · exact div_nonneg (productMass_nonneg μ w) h.le
        · have h2 : ¬ rel z w := fun hr => h1 (hrel z w hr)
          rw [ite_eq_right h2, ite_eq_right h1, zero_div]
    _ = _ := by
        rw [← sum_productMass_box, div_eq_mul_inv, Finset.sum_mul]
        simp only [div_eq_mul_inv]

/-- A record class that fixes the cosets of the entries indexed by `S` has return mass at most
the product of upper bounds `M i (B z)` for the coset masses, divided by the return
probability. -/
theorem classMass_record_le {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G]
    [AddCommGroup G] (μ : ι → Law G) (h : 0 < returnMass μ) (B : (ι → G) → AddSubgroup G)
    (S : ι → Prop) (rel : (ι → G) → (ι → G) → Prop)
    (hrel : ∀ z w, rel z w → ∀ i, S i → z i - w i ∈ B z)
    (M : ι → AddSubgroup G → ℝ) (hM : ∀ i H x, cosetMass (μ i) H x ≤ M i H) (z : ι → G) :
    (∑ w, if rel z w then (returnLaw μ h).mass w else 0) ≤
      (∏ i, if S i then M i (B z) else 1) / returnMass μ := by
  refine (classMass_record_le_box μ h B S rel hrel z).trans ?_
  refine div_le_div_of_nonneg_right ?_ h.le
  refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · split_ifs
    · exact cosetMass_nonneg _ _ _
    · exact zero_le_one
  · split_ifs
    · exact hM _ _ _
    · exact le_rfl

/-- The record cost. After a return of cost `d = -log P(return)`, let `B(Z)` be any subgroup
chosen from the returned tuple `Z`, and let `L` be any deterministic record of `Z` that
determines the cosets modulo `B(Z)` of the entries indexed by `S`. If every coset of `H` has
`μ_i`-mass at most `M i H`, then `𝔼 ∑_{i ∈ S} -log M_i(B) ≤ d + H(L)`. This is the divergence
bound of the paper: the conditional law at each record lies in a product of cosets. -/
theorem record_cost {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G] [AddCommGroup G]
    (μ : ι → Law G) (h : 0 < returnMass μ) (B : (ι → G) → AddSubgroup G) (S : ι → Prop)
    (rel : (ι → G) → (ι → G) → Prop) (hrefl : ∀ z, rel z z)
    (hrel : ∀ z w, rel z w → ∀ i, S i → z i - w i ∈ B z)
    (M : ι → AddSubgroup G → ℝ) (hMpos : ∀ i H, 0 < M i H)
    (hM : ∀ i H x, cosetMass (μ i) H x ≤ M i H) :
    ∑ z, (returnLaw μ h).mass z * ∑ i, (if S i then -bits (M i (B z)) else 0) ≤
      -bits (returnMass μ) + recordEntropy (returnLaw μ h) rel := by
  set ν := returnLaw μ h with hν
  set ρ := returnMass μ with hρ
  have hterm : ∀ z, ν.mass z * ∑ i, (if S i then -bits (M i (B z)) else 0) +
      ν.mass z * bits (∑ w, if rel z w then ν.mass w else 0) ≤ ν.mass z * -bits ρ := fun z => by
    rcases (ν.nonneg z).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ h0.le
      have hpos := lt_of_lt_of_le h0 (le_classMass ν rel z (hrefl z))
      have hle := bits_le_bits hpos (classMass_record_le μ h B S rel hrel M hM z)
      have hne : ∀ i, (if S i then M i (B z) else 1) ≠ 0 := fun i => by
        split_ifs
        · exact (hMpos i (B z)).ne'
        · exact one_ne_zero
      have hprod : 0 < ∏ i, (if S i then M i (B z) else 1) := Finset.prod_pos fun i _ => by
        split_ifs
        · exact hMpos i (B z)
        · exact zero_lt_one
      rw [div_eq_mul_inv, bits_mul hprod.ne' (inv_ne_zero h.ne'), bits_inv,
        bits_prod _ hne] at hle
      have hsplit : ∑ i, (if S i then -bits (M i (B z)) else 0) =
          -∑ i, bits (if S i then M i (B z) else 1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · rfl
        · rw [bits_one, neg_zero]
      rw [hsplit]
      linarith
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hterm z
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ν.total, one_mul] at hsum
  unfold recordEntropy
  linarith

/-- The record cost for difference laws: for any subgroup `B(Z)` chosen from the returned
tuple and any deterministic record `L` determining the cosets modulo `B(Z)` of the entries in
`S`, `𝔼 ∑_{j ∈ S} H₂(q_B X_j) ≤ d + H(L)`. The collision entropies use the original laws. -/
theorem collision_le_record_of_subset {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G]
    [AddCommGroup G] (p : ι → Law G) (h : 0 < returnMass (fun i => differenceLaw (p i)))
    (B : (ι → G) → AddSubgroup G) (S : ι → Prop) (rel : (ι → G) → (ι → G) → Prop)
    (hrefl : ∀ z, rel z z) (hrel : ∀ z w, rel z w → ∀ i, S i → z i - w i ∈ B z) :
    ∑ z, (returnLaw (fun i => differenceLaw (p i)) h).mass z *
        ∑ i, (if S i then collision (p i) (B z) else 0) ≤
      -bits (returnMass (fun i => differenceLaw (p i))) +
        recordEntropy (returnLaw (fun i => differenceLaw (p i)) h) rel :=
  record_cost (fun i => differenceLaw (p i)) h B S rel hrefl hrel
    (fun i H => ∑ u, (p i).mass u * cosetMass (p i) H u)
    (fun i H => collisionMass_pos (p i) H) (fun i H x => cosetMass_differenceLaw_le (p i) H x)

/-- The record cost for difference laws (equation `rect`, first inequality):
`𝔼_B ∑_j H₂(q_B X_j) ≤ d + H(L)` for the record `L = (B, q_B Z)` of the returned tuple `Z`,
where `B = B(Z)` is any subgroup chosen from the tuple. -/
theorem collision_le_record {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G]
    [AddCommGroup G] (p : ι → Law G) (h : 0 < returnMass (fun i => differenceLaw (p i)))
    (B : (ι → G) → AddSubgroup G) :
    ∑ z, (returnLaw (fun i => differenceLaw (p i)) h).mass z * ∑ i, collision (p i) (B z) ≤
      -bits (returnMass (fun i => differenceLaw (p i))) +
        recordEntropy (returnLaw (fun i => differenceLaw (p i)) h)
          (fun x y => B x = B y ∧ ∀ i, x i - y i ∈ B x) := by
  have := collision_le_record_of_subset p h B (fun _ => True)
    (fun x y => B x = B y ∧ ∀ i, x i - y i ∈ B x)
    (fun z => ⟨rfl, fun i => by simp⟩) (fun _ _ hzw i _ => hzw.2 i)
  simpa only [ite_true] using this

/-! ## The existence inequality of Theorem 1.4 -/

/-- Some value of a function is at most its mean under a law. -/
theorem exists_le_mean {I : Type} [Fintype I] [Nonempty I] (p : Law I) (f : I → ℝ) :
    ∃ x, f x ≤ ∑ y, p.mass y * f y := by
  obtain ⟨x, -, hx⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨x, ?_⟩
  calc f x = ∑ y, p.mass y * f x := by rw [← Finset.sum_mul, p.total, one_mul]
    _ ≤ ∑ y, p.mass y * f y := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hx y (Finset.mem_univ y)) (p.nonneg y)

/-- The return cost `d = H₂(X_1 + ⋯ + X_t)` is nonnegative. -/
theorem collisionEntropy_sum_nonneg {G : Type} [Fintype G] [AddCommGroup G] (t : ℕ)
    (p : Fin t → Law G) : 0 ≤ -bits (∑ z, (sumMass p z) ^ 2) := by
  rw [← returnMass_difference, neg_nonneg]
  exact bits_nonpos (returnMass_difference_pos p).le (returnMass_le_one _)

/-- Equation `rect`, from Theorem 2.1 and equation `low`. Condition independent differences
to sum to zero, at cost `d = H₂(X_1 + ⋯ + X_t)`, and apply Theorem 2.1 to the returned tuple
`Z`. The chosen subgroup `B = B(Z)` and the record `L = (B, q_B Z)` satisfy
`𝔼 ∑_j H₂(q_B X_j) ≤ d + H(L)`, `𝔼 ℓ(B) ≤ (1 + η)(q - 1)d` and `H(L) ≤ C q³ (q - 1)d / η`. -/
theorem rect_of_compression (hcomp : compression) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q t : ℕ, 2 ≤ q → 1 ≤ t →
      ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
      ∀ (p : Fin t → Law F) (η : ℝ), 0 < η → η ≤ 1 →
      ∃ B : (Fin t → F) → AddSubgroup F,
        let ν := returnLaw (fun i => differenceLaw (p i)) (returnMass_difference_pos p)
        let d := -bits (∑ z, (sumMass p z) ^ 2)
        let L := recordEntropy ν (fun x y => B x = B y ∧ ∀ i, x i - y i ∈ B x)
        (∑ z, ν.mass z * ∑ j, collision (p j) (B z) ≤ d + L) ∧
        (∑ z, ν.mass z * logSize (B z) ≤ (1 + η) * (((q : ℝ) - 1) * d)) ∧
        L ≤ C * (q : ℝ) ^ 3 * (((q : ℝ) - 1) * d) / η := by
  obtain ⟨C, hC1, hC⟩ := hcomp
  refine ⟨C, hC1, ?_⟩
  intro q t hq ht F _ _ hF p η hη0 hη1
  have hρ := returnMass_difference_pos p
  have hdD : -bits (∑ z, (sumMass p z) ^ 2) =
      -bits (returnMass (fun i => differenceLaw (p i))) := by
    rw [returnMass_difference]
  obtain ⟨B, hB1, hB2⟩ := hC q t hq ht F hF (returnLaw (fun i => differenceLaw (p i)) hρ) η
    hη0 hη1
  set ν := returnLaw (fun i => differenceLaw (p i)) hρ with hν
  set D := -bits (returnMass (fun i => differenceLaw (p i))) with hD
  set h := (∑ c : Fin t → Fin q, recordEntropy ν
      (fun x y => ∑ i, (c i).val • x i = ∑ i, (c i).val • y i)) / ((q : ℝ) ^ t) with hh
  have hB1' : ∑ x, ν.mass x * logSize (B x) ≤ (1 + η) * h := hB1
  have hB2' : recordEntropy ν (fun x y => B x = B y ∧ ∀ i, x i - y i ∈ B x) ≤
      C * (q : ℝ) ^ 3 * h / η := hB2
  have hlow : h ≤ ((q : ℝ) - 1) * D := mean_recordEntropy_form_le q t (by omega) _ hρ
  refine ⟨B, ?_, ?_, ?_⟩
  · show ∑ z, ν.mass z * ∑ j, collision (p j) (B z) ≤
      -bits (∑ z, (sumMass p z) ^ 2) +
        recordEntropy ν (fun x y => B x = B y ∧ ∀ i, x i - y i ∈ B x)
    rw [hdD]
    exact collision_le_record p hρ B
  · show ∑ z, ν.mass z * logSize (B z) ≤
      (1 + η) * (((q : ℝ) - 1) * -bits (∑ z, (sumMass p z) ^ 2))
    rw [hdD]
    exact hB1'.trans (mul_le_mul_of_nonneg_left hlow (by linarith))
  · show recordEntropy ν (fun x y => B x = B y ∧ ∀ i, x i - y i ∈ B x) ≤
      C * (q : ℝ) ^ 3 * (((q : ℝ) - 1) * -bits (∑ z, (sumMass p z) ^ 2)) / η
    rw [hdD]
    refine hB2'.trans (div_le_div_of_nonneg_right ?_ hη0.le)
    exact mul_le_mul_of_nonneg_left hlow (by positivity)

/-- Theorem 1.4, existence inequality, from Theorem 2.1. For `t ≥ 1` independent summands on
a group with `qG = 0`, `q ≥ 2`, some subgroup `B` satisfies
`ℓ(B) + ∑_j H₂(q_B X_j) ≤ C q⁴ d` with `d = H₂(X_1 + ⋯ + X_t)`. Take `η = 1` in equation
`rect` and average: some fixed subgroup costs at most the mean cost of the random one. -/
theorem mixing_exists_of_compression (hcomp : compression) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q t : ℕ, 2 ≤ q → 1 ≤ t →
      ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
      ∀ p : Fin t → Law F,
      let d := -bits (∑ z, (sumMass p z) ^ 2)
      let cost (B : AddSubgroup F) := logSize B + ∑ j, collision (p j) B
      ∃ B, cost B ≤ C * (q : ℝ) ^ 4 * d := by
  obtain ⟨C, hC1, hrect⟩ := rect_of_compression hcomp
  refine ⟨C + 3, by linarith, ?_⟩
  intro q t hq ht F _ _ hF p d cost
  obtain ⟨B, h1, h2, h3⟩ := hrect q t hq ht F hF p 1 one_pos le_rfl
  set ν := returnLaw (fun i => differenceLaw (p i)) (returnMass_difference_pos p) with hν
  set L := recordEntropy ν (fun x y => B x = B y ∧ ∀ i, x i - y i ∈ B x) with hL
  have h1' : ∑ z, ν.mass z * ∑ j, collision (p j) (B z) ≤ d + L := h1
  have h2' : ∑ z, ν.mass z * logSize (B z) ≤ (1 + 1) * (((q : ℝ) - 1) * d) := h2
  have h3' : L ≤ C * (q : ℝ) ^ 3 * (((q : ℝ) - 1) * d) / 1 := h3
  rw [div_one] at h3'
  have hd0 : 0 ≤ d := collisionEntropy_sum_nonneg t p
  have hmean : ∑ z, ν.mass z * cost (B z) ≤ d + (2 + C * (q : ℝ) ^ 3) * (((q : ℝ) - 1) * d) := by
    have hsplit : ∑ z, ν.mass z * cost (B z) =
        ∑ z, ν.mass z * logSize (B z) + ∑ z, ν.mass z * ∑ j, collision (p j) (B z) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => mul_add _ _ _
    rw [hsplit]
    linarith
  have : Nonempty (Fin t → F) := ⟨0⟩
  obtain ⟨z0, hz0⟩ := exists_le_mean ν (fun z => cost (B z))
  refine ⟨B z0, ?_⟩
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hC0 : 0 ≤ C * (q : ℝ) ^ 3 := by positivity
  have hq4 : (q : ℝ) ≤ (q : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have hkey : (C + 3) * (q : ℝ) ^ 4 * d - (d + (2 + C * (q : ℝ) ^ 3) * (((q : ℝ) - 1) * d)) =
      d * (3 * (q : ℝ) ^ 4 - 2 * q + 1 + C * (q : ℝ) ^ 3) := by ring
  have hpos : 0 ≤ d * (3 * (q : ℝ) ^ 4 - 2 * q + 1 + C * (q : ℝ) ^ 3) :=
    mul_nonneg hd0 (by nlinarith)
  linarith

/-- The two estimates together give the simultaneous minimum formula. -/
theorem mixing_of_compression (hc : compression) : mixing := by
  obtain ⟨C, hC, h⟩ := mixing_exists_of_compression hc
  exact ⟨C, hC, fun q t hq ht F _ _ kill p =>
    ⟨mixing_lower p, h q t hq ht F kill p⟩⟩

end ApproximateDuality
