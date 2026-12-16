module

public import ADReturn
public import ADNoise

/-! # The four blocks of Lemma nine

Probability preliminaries for Section 4 (`noise.tex`, Lemma nine), built on the return
toolkit of Section 3.

* Convolution: `sumMass_append`, `repeatedMass_add`, and the cyclic list
  `cycleLaws p n` of `n` copies of the list `p`, whose sum has law `repeatedMass p n`
  (`sumMass_cycleLaws`).
* Monotonicity of `d_j = H₂(P^{*j})` (`repeatedCollision_mono`).
* Difference laws: a sum of independent differences has the law of `S - S'`
  (`sumMass_differenceLaw`), with maximal mass at zero (`sumMass_differenceLaw_le`).

All logarithms are in bits. -/

public section
noncomputable section

namespace ApproximateDuality

open scoped BigOperators
open Classical

/-! ## Unfolding the integrated vocabulary -/

/-- Product masses are products of the coordinate masses. -/
theorem productMass_eq {ι G : Type} [Fintype ι] [Fintype G] [AddCommGroup G]
    (μ : ι → Law G) (z : ι → G) : productMass μ z = ∏ i, (μ i).mass (z i) := by
  have h := sum_productMass_box μ ⊥ (fun _ => True) z
  simpa [AddSubgroup.mem_bot, sub_eq_zero, cosetMass, ← funext_iff] using h

/-- Image masses as expectations of indicators. -/
theorem pushMass_eq_sum_mul {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq Y] (p : Law I)
    (f : I → Y) (y : Y) : pushMass p f y = ∑ x, p.mass x * if f x = y then 1 else 0 := by
  rw [sum_mul_comp p f (fun y' => if y' = y then 1 else 0)]
  simp

/-- Image masses as sums of masses. -/
theorem pushMass_eq {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq Y] (p : Law I)
    (f : I → Y) (y : Y) : pushMass p f y = ∑ x, if f x = y then p.mass x else 0 := by
  rw [pushMass_eq_sum_mul]
  simp

/-- The image of an image law: masses of `k ∘ h` are sums of masses of `h`. -/
theorem pushMass_comp {I Y Z : Type} [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq Z]
    (p : Law I) (h : I → Y) (k : Y → Z) (z : Z) :
    pushMass p (fun x => k (h x)) z = ∑ y, pushMass p h y * if k y = z then 1 else 0 := by
  rw [pushMass_eq_sum_mul]
  exact sum_mul_comp p h (fun y => if k y = z then 1 else 0)

/-! ## Convolution -/

/-- Sums over tuples indexed by `Fin (m + n)` split into sums over the two parts. -/
theorem sum_fin_append {α : Type} [Fintype α] {m n : ℕ} (F : (Fin (m + n) → α) → ℝ) :
    ∑ w, F w = ∑ u : Fin m → α, ∑ v : Fin n → α, F (Fin.append u v) := by
  rw [← (Fin.appendEquiv m n).sum_comp F, Fintype.sum_prod_type]
  rfl

/-- Convolution: the sum of the draws from an appended family has the convolved law. -/
theorem sumMass_append {G : Type} [Fintype G] [AddCommGroup G] {m n : ℕ}
    (P : Fin m → Law G) (Q : Fin n → Law G) (z : G) :
    sumMass (Fin.append P Q) z = ∑ x, sumMass P x * sumMass Q (z - x) := by
  rw [sum_sumMass_mul P (fun x => sumMass Q (z - x))]
  unfold sumMass
  rw [sum_fin_append]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Fin.sum_univ_add, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  by_cases h : ∑ i, u i + ∑ j, v j = z
  · have h' : ∑ j, v j = z - ∑ i, u i := eq_sub_iff_add_eq'.mpr h
    simp [h']
  · have h' : ¬ ∑ j, v j = z - ∑ i, u i := fun h' => h (eq_sub_iff_add_eq'.mp h')
    simp [h, h']

/-- A single draw. -/
theorem sumMass_fin_one {G : Type} [Fintype G] [AddCommGroup G] (P : Fin 1 → Law G) (z : G) :
    sumMass P z = (P 0).mass z := by
  unfold sumMass
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) G) _
    (fun y => if y = z then (P 0).mass y else 0) fun xs => by simp]
  simp

/-- Reindexing a family along an equality of lengths does not change the law of the sum. -/
theorem sumMass_cast {G : Type} [Fintype G] [AddCommGroup G] {m n : ℕ} (h : m = n)
    (P : Fin n → Law G) : sumMass (fun i : Fin m => P (Fin.cast h i)) = sumMass P := by
  subst h
  rfl

/-- Repetition is a convolution semigroup: `P^{*(m+n)} = P^{*m} * P^{*n}`. -/
theorem repeatedMass_add {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ} (p : Fin k → Law G)
    (m n : ℕ) (z : G) :
    repeatedMass p (m + n) z = ∑ x, repeatedMass p m x * repeatedMass p n (z - x) := by
  have hc : (fun _ : Fin (m + n) => sumLaw p) =
      Fin.append (fun _ : Fin m => sumLaw p) (fun _ : Fin n => sumLaw p) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  simp only [repeatedMass_eq]
  rw [hc, sumMass_append]

/-- One repetition of the list is the sum of the list. -/
theorem repeatedMass_one {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ} (p : Fin k → Law G)
    (z : G) : repeatedMass p 1 z = sumMass p z := by
  rw [repeatedMass_eq, sumMass_fin_one, sumLaw_mass]

/-! ## Cyclic lists -/

/-- The list `p` written out `n` times: entry `i` of the long list is entry `i mod k` of `p`. -/
@[expose] def cycleLaws {G : Type} [Fintype G] {k : ℕ} (p : Fin k → Law G) (n : ℕ) :
    Fin (n * k) → Law G :=
  fun i => p i.modNat

/-- The list written out `n + 1` times is the list written out `n` times, then the list. -/
theorem cycleLaws_succ {G : Type} [Fintype G] {k : ℕ} (p : Fin k → Law G) (n : ℕ)
    (i : Fin ((n + 1) * k)) :
    cycleLaws p (n + 1) i = Fin.append (cycleLaws p n) p (Fin.cast (Nat.succ_mul n k) i) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = Fin.cast (Nat.succ_mul n k).symm j :=
    ⟨Fin.cast (Nat.succ_mul n k) i, by simp⟩
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    unfold cycleLaws
    congr 1
    ext
    rw [Fin.coe_modNat, Fin.val_cast, Fin.val_natAdd, Nat.mul_add_mod', Nat.mod_eq_of_lt b.isLt]

/-- The sum of the list written out `n` times has the law `P^{*n}` of `n` repetitions. -/
theorem sumMass_cycleLaws {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ}
    (p : Fin k → Law G) (n : ℕ) (z : G) : sumMass (cycleLaws p n) z = repeatedMass p n z := by
  induction n generalizing z with
  | zero =>
    have hc : cycleLaws p 0 = fun i => (Fin.elim0 : Fin 0 → Law G) (Fin.cast (Nat.zero_mul k) i) :=
      funext fun i => (Fin.cast (Nat.zero_mul k) i).elim0
    rw [hc, sumMass_cast, repeatedMass_eq, Subsingleton.elim (fun _ : Fin 0 => sumLaw p) Fin.elim0]
  | succ n ih =>
    have hc : cycleLaws p (n + 1) =
        fun i => Fin.append (cycleLaws p n) p (Fin.cast (Nat.succ_mul n k) i) :=
      funext (cycleLaws_succ p n)
    rw [hc, sumMass_cast (Nat.succ_mul n k) (Fin.append (cycleLaws p n) p), sumMass_append,
      repeatedMass_add p n 1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ih, repeatedMass_one]

/-! ## Monotonicity of `d_j` -/

/-- The collision probabilities `‖P^{*j}‖²` are nonincreasing in `j`. -/
theorem antitone_sum_sq_repeatedMass {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ}
    (p : Fin k → Law G) : Antitone fun j => ∑ z, repeatedMass p j z ^ 2 :=
  antitone_nat_of_succ_le fun j => sum_sq_repeatedMass_succ_le p j

/-! ## Sums of independent differences -/

/-- A sum of independent differences `∑ᵢ (Xᵢ - Xᵢ')` has the law of `S - S'` for two
independent copies `S, S'` of `∑ᵢ Xᵢ`. -/
theorem sumMass_differenceLaw {G : Type} [Fintype G] [AddCommGroup G] {t : ℕ}
    (P : Fin t → Law G) (y : G) :
    sumMass (fun i => differenceLaw (P i)) y = ∑ x, sumMass P x * sumMass P (x - y) := by
  rw [sum_sumMass_mul P (fun x => sumMass P (x - y))]
  have hprod : ∀ zs : Fin t → G, ∏ i, (differenceLaw (P i)).mass (zs i) =
      ∑ xs : Fin t → G, (∏ i, (P i).mass (xs i)) * ∏ i, (P i).mass (xs i - zs i) :=
    fun zs => by
      simp only [differenceLaw_mass]
      rw [Fintype.prod_sum (fun i x => (P i).mass x * (P i).mass (x - zs i))]
      exact Finset.sum_congr rfl fun xs _ => Finset.prod_mul_distrib
  have hinner : ∀ xs : Fin t → G,
      (∑ zs : Fin t → G, if ∑ i, zs i = y then ∏ i, (P i).mass (xs i - zs i) else 0) =
        sumMass P (∑ i, xs i - y) := fun xs => by
    unfold sumMass
    refine Fintype.sum_equiv (Equiv.subLeft xs) _ _ fun zs => ?_
    simp only [Equiv.subLeft_apply, Pi.sub_apply, Finset.sum_sub_distrib, sub_right_inj]
  calc sumMass (fun i => differenceLaw (P i)) y
      = ∑ zs : Fin t → G, ∑ xs : Fin t → G, (∏ i, (P i).mass (xs i)) *
          (if ∑ i, zs i = y then ∏ i, (P i).mass (xs i - zs i) else 0) := by
        unfold sumMass
        refine Finset.sum_congr rfl fun zs _ => ?_
        split_ifs
        · exact hprod zs
        · simp
    _ = ∑ xs : Fin t → G, (∏ i, (P i).mass (xs i)) *
          ∑ zs : Fin t → G, (if ∑ i, zs i = y then ∏ i, (P i).mass (xs i - zs i) else 0) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = _ := by simp only [hinner]

/-- A sum of independent differences is most likely to vanish:
`P(∑ᵢ (Xᵢ - Xᵢ') = y) ≤ ∑ₓ P(∑ᵢ Xᵢ = x)²`. -/
theorem sumMass_differenceLaw_le {G : Type} [Fintype G] [AddCommGroup G] {t : ℕ}
    (P : Fin t → Law G) (y : G) :
    sumMass (fun i => differenceLaw (P i)) y ≤ ∑ x, sumMass P x ^ 2 := by
  rw [sumMass_differenceLaw]
  simpa only [← sub_eq_add_neg] using sum_mul_translate_le (sumMass P) (-y)

/-- Summing a function of the entries of the cyclic list counts each entry `n` times. -/
theorem sum_cycleLaws {G : Type} [Fintype G] {k : ℕ} (p : Fin k → Law G) (n : ℕ)
    (F : Law G → ℝ) : ∑ i, F (cycleLaws p n i) = n * ∑ l, F (p l) := by
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun x => F (p x.2)) fun i => by
    simp [cycleLaws]]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## Tuples on appended index sets -/

/-- The first `m` entries of a tuple indexed by `Fin (m + n)`. -/
@[expose] def headPart {α : Type} {m n : ℕ} (w : Fin (m + n) → α) : Fin m → α :=
  fun i => w (Fin.castAdd n i)

/-- The last `n` entries of a tuple indexed by `Fin (m + n)`. -/
@[expose] def tailPart {α : Type} {m n : ℕ} (w : Fin (m + n) → α) : Fin n → α :=
  fun j => w (Fin.natAdd m j)

/-- The head of an appended tuple. -/
@[simp] theorem headPart_append {α : Type} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    headPart (Fin.append u v) = u :=
  funext fun i => Fin.append_left u v i

/-- The tail of an appended tuple. -/
@[simp] theorem tailPart_append {α : Type} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    tailPart (Fin.append u v) = v :=
  funext fun j => Fin.append_right u v j

/-- Applying a function entrywise commutes with appending. -/
theorem comp_fin_append {α β : Type} {m n : ℕ} (f : α → β) (u : Fin m → α) (v : Fin n → α) :
    (fun i => f (Fin.append u v i)) = Fin.append (fun i => f (u i)) (fun i => f (v i)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- For a tuple on three appended blocks, the sum of the middle block (`Y₁`). -/
@[expose] def blockY₁ {G : Type} [AddCommGroup G] {m n₁ n₂ : ℕ}
    (w : Fin (m + (n₁ + n₂)) → G) : G :=
  ∑ i, headPart (tailPart w) i

/-- For a tuple on three appended blocks, the sum of the last block (`Y₂`). -/
@[expose] def blockY₂ {G : Type} [AddCommGroup G] {m n₁ n₂ : ℕ}
    (w : Fin (m + (n₁ + n₂)) → G) : G :=
  ∑ i, tailPart (tailPart w) i

/-- Grouping two independent blocks by their sums. -/
theorem sum_sumMass_mul_two {G : Type} [Fintype G] [AddCommGroup G] {n₁ n₂ : ℕ}
    (P₁ : Fin n₁ → Law G) (P₂ : Fin n₂ → Law G) (K : G → G → ℝ) :
    ∑ y₁, ∑ y₂, sumMass P₁ y₁ * sumMass P₂ y₂ * K y₁ y₂ =
      ∑ u : Fin n₁ → G, ∑ v : Fin n₂ → G,
        (∏ i, (P₁ i).mass (u i)) * (∏ i, (P₂ i).mass (v i)) * K (∑ i, u i) (∑ i, v i) := by
  have h1 : ∀ y₁, ∑ y₂, sumMass P₁ y₁ * sumMass P₂ y₂ * K y₁ y₂ =
      sumMass P₁ y₁ * ∑ y₂, sumMass P₂ y₂ * K y₁ y₂ := fun y₁ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [h1]
  rw [sum_sumMass_mul P₁]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_sumMass_mul P₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- Expectations after the return of three appended blocks of independent draws. The first
block `Z` keeps its entries and the other two are summed (`Y₁`, `Y₂`): before conditioning
these are independent, and the return only adds the constraint `∑ Z + Y₁ + Y₂ = 0`. -/
theorem sum_returnLaw_blocks {G : Type} [Fintype G] [AddCommGroup G] {m n₁ n₂ : ℕ}
    (μZ : Fin m → Law G) (μ₁ : Fin n₁ → Law G) (μ₂ : Fin n₂ → Law G)
    (μ : Fin (m + (n₁ + n₂)) → Law G) (hμ : μ = Fin.append μZ (Fin.append μ₁ μ₂))
    (h : 0 < returnMass μ) (Φ : (Fin m → G) → G → G → ℝ) :
    ∑ w, (returnLaw μ h).mass w * Φ (headPart w) (blockY₁ w) (blockY₂ w) =
      (∑ zs, ∑ y₁, ∑ y₂, (∏ i, (μZ i).mass (zs i)) * sumMass μ₁ y₁ * sumMass μ₂ y₂ *
        (if ∑ i, zs i + (y₁ + y₂) = 0 then Φ zs y₁ y₂ else 0)) / returnMass μ := by
  have hnum : ∑ w, (if ∑ i, w i = 0 then productMass μ w else 0) *
        Φ (headPart w) (blockY₁ w) (blockY₂ w) =
      ∑ zs, ∑ y₁, ∑ y₂, (∏ i, (μZ i).mass (zs i)) * sumMass μ₁ y₁ * sumMass μ₂ y₂ *
        (if ∑ i, zs i + (y₁ + y₂) = 0 then Φ zs y₁ y₂ else 0) := by
    subst hμ
    rw [sum_fin_append]
    refine Finset.sum_congr rfl fun zs _ => ?_
    rw [sum_fin_append]
    simp only [headPart_append, tailPart_append, blockY₁, blockY₂, productMass_eq,
      Fin.sum_univ_add, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
    have e : ∀ y₁ y₂, (∏ i, (μZ i).mass (zs i)) * sumMass μ₁ y₁ * sumMass μ₂ y₂ *
        (if ∑ i, zs i + (y₁ + y₂) = 0 then Φ zs y₁ y₂ else 0) =
        sumMass μ₁ y₁ * sumMass μ₂ y₂ * ((∏ i, (μZ i).mass (zs i)) *
          if ∑ i, zs i + (y₁ + y₂) = 0 then Φ zs y₁ y₂ else 0) := fun _ _ => by ring
    simp only [e]
    rw [sum_sumMass_mul_two]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [div_eq_mul_inv, ← hnum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [returnLaw_mass]
  ring

/-! ## Entropy and conditional independence from the joint law -/

/-- Exact conditional independence. Suppose the joint law of `(U, V)` is a product `f(u) g(v)`
restricted to the constraint `c(u) = c'(v)`. Then `U` and `V` are conditionally independent
given `S = c(U)`: `P(U = u, V = v, S = s) P(S = s) = P(U = u, S = s) P(V = v, S = s)`. -/
theorem condIndep_of_factor {I α β γ : Type} [Fintype I] [Fintype α] [Fintype β] [Fintype γ]
    (ν : Law I) (U : I → α) (V : I → β) (c : α → γ) (c' : β → γ) (f : α → ℝ) (g : β → ℝ)
    (hJ : ∀ u v, pushMass ν (fun w => (U w, V w)) (u, v) = if c u = c' v then f u * g v else 0)
    (u : α) (v : β) (s : γ) :
    pushMass ν (fun w => (U w, V w, c (U w))) (u, v, s) * pushMass ν (fun w => c (U w)) s =
      pushMass ν (fun w => (U w, c (U w))) (u, s) *
        pushMass ν (fun w => (V w, c (U w))) (v, s) := by
  let J := pushMass ν (fun w => (U w, V w))
  set F : ℝ := ∑ u', if c u' = s then f u' else 0 with hF
  set Gs : ℝ := ∑ v', if c' v' = s then g v' else 0 with hGs
  -- the four laws, written through the joint law `J`
  have hUVS : pushMass ν (fun w => (U w, V w, c (U w))) (u, v, s) =
      if c u = s then J (u, v) else 0 := by
    rw [pushMass_comp ν (fun w => (U w, V w)) (fun y => (y.1, y.2, c y.1)),
      Fintype.sum_eq_single (u, v)]
    · by_cases h : c u = s <;> simp [h,J]
    · rintro ⟨u', v'⟩ hy
      have : ¬ (u' = u ∧ v' = v ∧ c u' = s) := fun h => hy (by rw [h.1, h.2.1])
      simp [this]
  have hS : pushMass ν (fun w => c (U w)) s = F * Gs := by
    rw [pushMass_comp ν (fun w => (U w, V w)) (fun y => c y.1), Fintype.sum_prod_type, hF, hGs,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
    rw [hJ]
    by_cases h1 : c u' = s
    · by_cases h2 : c' v' = s
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
    · simp [h1]
  have hUS : pushMass ν (fun w => (U w, c (U w))) (u, s) =
      if c u = s then f u * Gs else 0 := by
    rw [pushMass_comp ν (fun w => (U w, V w)) (fun y => (y.1, c y.1)), Fintype.sum_prod_type,
      Fintype.sum_eq_single u]
    · by_cases h1 : c u = s
      · rw [ite_eq_left h1, hGs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v' _ => ?_
        rw [hJ]
        by_cases h2 : c' v' = s
        · simp [h1, h2]
        · have h3 : ¬ c u = c' v' := fun h => h2 (h ▸ h1)
          simp [h2, h3]
      · simp [h1]
    · intro u' hu'
      simp [hu']
  have hVS : pushMass ν (fun w => (V w, c (U w))) (v, s) =
      if c' v = s then g v * F else 0 := by
    rw [pushMass_comp ν (fun w => (U w, V w)) (fun y => (y.2, c y.1)), Fintype.sum_prod_type]
    have hcol : ∀ u', (∑ v', J (u', v') * if ((u', v').2, c (u', v').1) = (v, s) then 1 else 0) =
        if c u' = s then J (u', v) else 0 := fun u' => by
      rw [Fintype.sum_eq_single v]
      · by_cases h : c u' = s <;> simp [h]
      · intro v' hv'
        simp [hv']
    unfold J at hcol
    simp only [hcol]
    by_cases h2 : c' v = s
    · rw [ite_eq_left h2, hF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [hJ]
      by_cases h1 : c u' = s
      · simp [h1, h2, mul_comm]
      · simp [h1]
    · rw [ite_eq_right h2]
      refine Finset.sum_eq_zero fun u' _ => ?_
      rw [hJ]
      by_cases h1 : c u' = s
      · simp [h1, Ne.symm h2]
      · simp [h1]
  rw [hUVS, hS, hUS, hVS, show J (u,v) = _ from hJ u v]
  by_cases h1 : c u = s
  · by_cases h2 : c' v = s
    · simp [h1, h2]
      ring
    · simp [h1, h2, Ne.symm h2]
  · simp [h1]

/-! ## The four blocks of Lemma nine -/

/-- The laws of Lemma nine: `2a` copies of the list (whose entries form the tuple `Z`), then
two blocks of `a` copies each (whose sums are `Y₁` and `Y₂`); `4a` copies in all. Entry `i`
of each block is entry `i mod k` of the list. -/
@[expose] def blockLaws {G : Type} [Fintype G] {k : ℕ} (p : Fin k → Law G) (a : ℕ) :
    Fin (2 * a * k + (a * k + a * k)) → Law G :=
  Fin.append (cycleLaws p (2 * a)) (Fin.append (cycleLaws p a) (cycleLaws p a))

/-- The returned four blocks: independent differences `X - X'` for each of the `4a` copies of
the list, conditioned to sum to zero. -/
@[expose] def blockReturn {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ} (p : Fin k → Law G)
    (a : ℕ) : Law (Fin (2 * a * k + (a * k + a * k)) → G) :=
  returnLaw (fun i => differenceLaw (blockLaws p a i)) (returnMass_difference_pos _)

/-- The entries of `Z` are draws from the list, read cyclically. -/
@[simp] theorem blockLaws_castAdd {G : Type} [Fintype G] {k : ℕ} (p : Fin k → Law G) (a : ℕ)
    (i : Fin (2 * a * k)) : blockLaws p a (Fin.castAdd (a * k + a * k) i) = p i.modNat := by
  unfold blockLaws
  rw [Fin.append_left]
  rfl

/-- The four blocks together are `4a` repetitions of the list. -/
theorem sumMass_blockLaws {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ} (p : Fin k → Law G)
    (a : ℕ) (z : G) : sumMass (blockLaws p a) z = repeatedMass p (4 * a) z := by
  have h2 : ∀ y, sumMass (Fin.append (cycleLaws p a) (cycleLaws p a)) y =
      repeatedMass p (2 * a) y := fun y => by
    rw [sumMass_append, two_mul, repeatedMass_add]
    simp only [sumMass_cycleLaws]
  unfold blockLaws
  rw [sumMass_append, show 4 * a = 2 * a + 2 * a by ring, repeatedMass_add]
  simp only [sumMass_cycleLaws, h2]

/-- The return probability of the four blocks is `2^{-d}` with `d = d_{4a}`. -/
theorem returnMass_blockLaws {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ}
    (p : Fin k → Law G) (a : ℕ) :
    returnMass (fun i => differenceLaw (blockLaws p a i)) =
      ∑ z, repeatedMass p (4 * a) z ^ 2 := by
  rw [returnMass_difference]
  simp only [sumMass_blockLaws]

/-- The differences of the four blocks, block by block. -/
theorem differenceLaw_blockLaws {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ}
    (p : Fin k → Law G) (a : ℕ) :
    (fun i => differenceLaw (blockLaws p a i)) =
      Fin.append (fun i => differenceLaw (cycleLaws p (2 * a) i))
        (Fin.append (fun i => differenceLaw (cycleLaws p a i))
          (fun i => differenceLaw (cycleLaws p a i))) := by
  unfold blockLaws
  rw [comp_fin_append, comp_fin_append]

/-- Expectations under the returned four blocks. Before the return, `Z` (the differences of
the first `2a` copies, entry by entry), `Y₁` and `Y₂` (the sums of the differences of the
next two blocks of `a` copies) are independent; the return adds the constraint
`∑ Z + Y₁ + Y₂ = 0` and divides by its probability `2^{-d}`. -/
theorem sum_blockReturn_mul {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ}
    (p : Fin k → Law G) (a : ℕ) (Φ : (Fin (2 * a * k) → G) → G → G → ℝ) :
    ∑ w, (blockReturn p a).mass w * Φ (headPart w) (blockY₁ w) (blockY₂ w) =
      (∑ zs, ∑ y₁, ∑ y₂, (∏ i, (differenceLaw (cycleLaws p (2 * a) i)).mass (zs i)) *
        sumMass (fun i => differenceLaw (cycleLaws p a i)) y₁ *
        sumMass (fun i => differenceLaw (cycleLaws p a i)) y₂ *
        (if ∑ i, zs i + (y₁ + y₂) = 0 then Φ zs y₁ y₂ else 0)) /
      ∑ z, repeatedMass p (4 * a) z ^ 2 := by
  rw [← returnMass_blockLaws]
  exact sum_returnLaw_blocks _ _ _ _ (differenceLaw_blockLaws p a) _ Φ

/-- The joint law of `Z` and the pair `(Y₁, Y₂)` after the return. -/
theorem pushMass_blockReturn_joint {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ}
    (p : Fin k → Law G) (a : ℕ) (zs : Fin (2 * a * k) → G) (y : G × G) :
    pushMass (blockReturn p a) (fun w => (headPart w, (blockY₁ w, blockY₂ w))) (zs, y) =
      if ∑ i, zs i = -(y.1 + y.2) then
        (∏ i, (differenceLaw (cycleLaws p (2 * a) i)).mass (zs i)) /
            (∑ z, repeatedMass p (4 * a) z ^ 2) *
          (sumMass (fun i => differenceLaw (cycleLaws p a i)) y.1 *
            sumMass (fun i => differenceLaw (cycleLaws p a i)) y.2)
      else 0 := by
  rw [pushMass_eq_sum_mul, sum_blockReturn_mul p a
    (fun zs' y₁ y₂ => if (zs', (y₁, y₂)) = (zs, y) then 1 else 0)]
  rw [Fintype.sum_eq_single zs]
  · rw [Fintype.sum_eq_single y.1]
    · rw [Fintype.sum_eq_single y.2]
      · have hy : (zs, (y.1, y.2)) = (zs, y) := rfl
        rw [ite_eq_left hy]
        by_cases hc : ∑ i, zs i = -(y.1 + y.2)
        · rw [ite_eq_left (add_eq_zero_iff_eq_neg.mpr hc), ite_eq_left hc]
          ring
        · rw [ite_eq_right (fun h => hc (add_eq_zero_iff_eq_neg.mp h)), ite_eq_right hc]
          ring
      · intro y₂ hy₂
        have : ¬ (zs, (y.1, y₂)) = (zs, y) := fun h => hy₂ (congrArg (fun q => q.2.2) h)
        rw [ite_eq_right this]
        simp
    · intro y₁ hy₁
      refine Finset.sum_eq_zero fun y₂ _ => ?_
      have : ¬ (zs, (y₁, y₂)) = (zs, y) := fun h => hy₁ (congrArg (fun q => q.2.1) h)
      rw [ite_eq_right this]
      simp
  · intro x hx
    refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => ?_
    have : ¬ (x, (y₁, y₂)) = (zs, y) := fun h => hx (congrArg Prod.fst h)
    rw [ite_eq_right this]
    simp

/-- The law of the pair `(Y₁, Y₂)` after the return:
`P(Y₁ = y₁, Y₂ = y₂) = P(∑ Z = -(y₁ + y₂)) P(Y₁ = y₁) P(Y₂ = y₂) / 2^{-d}` in terms of the
laws before the return. -/
theorem pushMass_blockReturn_pair {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ}
    (p : Fin k → Law G) (a : ℕ) (y : G × G) :
    pushMass (blockReturn p a) (fun w => (blockY₁ w, blockY₂ w)) y =
      sumMass (fun i => differenceLaw (cycleLaws p (2 * a) i)) (-(y.1 + y.2)) *
        (sumMass (fun i => differenceLaw (cycleLaws p a i)) y.1 *
          sumMass (fun i => differenceLaw (cycleLaws p a i)) y.2) /
        ∑ z, repeatedMass p (4 * a) z ^ 2 := by
  rw [pushMass_comp (blockReturn p a) (fun w => (headPart w, (blockY₁ w, blockY₂ w))) Prod.snd y,
    Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    pushMass_blockReturn_joint]
  unfold sumMass
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun zs _ => ?_
  split_ifs <;> ring

/-- Lemma nine, atoms of the pair: `P(Y₁ = y₁, Y₂ = y₂) ≤ ‖P^{*a}‖⁶ / ‖P^{*4a}‖²`, since
before the return each of the three factors is largest at zero. -/
theorem pushMass_blockReturn_pair_le {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ}
    (p : Fin k → Law G) (a : ℕ) (y : G × G) :
    pushMass (blockReturn p a) (fun w => (blockY₁ w, blockY₂ w)) y ≤
      (∑ z, repeatedMass p a z ^ 2) ^ 3 / ∑ z, repeatedMass p (4 * a) z ^ 2 := by
  rw [pushMass_blockReturn_pair]
  have ca := sum_sq_repeatedMass_pos p a
  have c4 := sum_sq_repeatedMass_pos p (4 * a)
  have h2a : sumMass (fun i => differenceLaw (cycleLaws p (2 * a) i)) (-(y.1 + y.2)) ≤
      ∑ z, repeatedMass p a z ^ 2 := by
    refine (sumMass_differenceLaw_le _ _).trans ?_
    simp only [sumMass_cycleLaws]
    exact antitone_sum_sq_repeatedMass p (by omega : a ≤ 2 * a)
  have ha : ∀ y', sumMass (fun i => differenceLaw (cycleLaws p a i)) y' ≤
      ∑ z, repeatedMass p a z ^ 2 := fun y' =>
    (sumMass_differenceLaw_le _ _).trans (le_of_eq (by simp only [sumMass_cycleLaws]))
  refine div_le_div_of_nonneg_right ?_ c4.le
  rw [pow_three]
  exact mul_le_mul h2a (mul_le_mul (ha _) (ha _) (sumMass_nonneg _ _) ca.le)
    (mul_nonneg (sumMass_nonneg _ _) (sumMass_nonneg _ _)) ca.le

/-- Lemma nine, explicit joint atom estimate: with `d = d_{4a}`, every atom of the pair
`(Y₁, Y₂)` has probability at most `2^{d - 3 d_a}`. -/
theorem pushMass_blockReturn_pair_le_rpow {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ}
    (p : Fin k → Law G) (a : ℕ) (y : G × G) :
    pushMass (blockReturn p a) (fun w => (blockY₁ w, blockY₂ w)) y ≤
      (2 : ℝ) ^ (-bits (∑ z, repeatedMass p (4 * a) z ^ 2) -
        3 * -bits (∑ z, repeatedMass p a z ^ 2)) := by
  have ca := sum_sq_repeatedMass_pos p a
  have c4 := sum_sq_repeatedMass_pos p (4 * a)
  have hq : 0 < (∑ z, repeatedMass p a z ^ 2) ^ 3 / ∑ z, repeatedMass p (4 * a) z ^ 2 :=
    div_pos (pow_pos ca 3) c4
  have he : -bits (∑ z, repeatedMass p (4 * a) z ^ 2) -
      3 * -bits (∑ z, repeatedMass p a z ^ 2) =
      bits ((∑ z, repeatedMass p a z ^ 2) ^ 3 / ∑ z, repeatedMass p (4 * a) z ^ 2) := by
    rw [bits_div (pow_pos ca 3) c4, bits_pow]
    push_cast
    ring
  rw [he, rpow_bits hq]
  exact pushMass_blockReturn_pair_le p a y

end ApproximateDuality
