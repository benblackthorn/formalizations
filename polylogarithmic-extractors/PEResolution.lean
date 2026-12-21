module

public import ADImage
public import PEName
import ADBlocks
import ADProjection
import WMultiProduct
import WProductLaw
import WVote

public section
noncomputable section

/-! # Pointwise predictions for a linear combination -/

section

open Classical

namespace PolylogExtractors

namespace Path

open Finset

variable {n u v : ℕ}

/-- Independent samples are convenient for the marginals. The error
    analysis only uses the union bound at a single entry. -/
theorem lincomb {I : Type} [Fintype I] (c : I → ℝ)
    (f : I → Word n → Word n → ℝ) {ε : ℝ} {r : ℕ}
    (h : ∀ i, WalshRank.PRank (f i) r ε) :
    WalshRank.PRank (fun x y => ∑ i, c i * f i x y)
      (Fintype.card I * r) (Fintype.card I * ε) := by
  choose Ω inst p M hp hs hM he using h
  let w := fun t : (∀ i, Ω i) => ∏ i, p i (t i)
  let A := fun (t : ∀ i, Ω i) (i : I) =>
    ((Matrix.of fun _ _ => (c i : ℂ)) : WalshRank.CM n).hadamard (M i (t i))
  have hw : ∀ t, 0 ≤ w t := fun _ => prod_nonneg fun i _ => hp i _
  refine ⟨(∀ i, Ω i), inferInstance, w, fun t => ∑ i, A t i, hw, ?_, ?_, ?_⟩
  · unfold w
    rw [← Fintype.prod_sum p]
    simp [hs]
  · intro t
    refine (WalshRank.rank_sum_le univ (A t)).trans ?_
    have hr (i : I) : (A t i).rank ≤ r :=
      (WalshRank.rank_hadamard_le _ _).trans
        ((Nat.mul_le_mul (WalshRank.rank_const_le _) (hM i (t i))).trans (one_mul r).le)
    simpa using (sum_le_sum (s := univ) fun i _ => hr i)
  intro x y
  let good := fun i (a : Ω i) => M i a x y = (f i x y : ℂ)
  let fail := fun i (t : ∀ i, Ω i) => if good i (t i) then 0 else w t
  have hf : ∀ i t, 0 ≤ fail i t := fun i t => by
    unfold fail
    split
    · exact le_rfl
    · exact hw _
  refine le_trans (b := ∑ t, ∑ i, fail i t) ?_ ?_
  · refine sum_le_sum fun t _ => ?_
    by_cases hg : ∀ i, good i (t i)
    · have eq : (∑ i, A t i) x y = ↑(∑ i, c i * f i x y) := by
        rw [Matrix.sum_apply, Complex.ofReal_sum]
        refine sum_congr rfl fun i _ => ?_
        change (c i : ℂ) * M i (t i) x y = _
        rw [Complex.ofReal_mul, hg i]
      rw [ite_eq_left eq]
      exact sum_nonneg fun i _ => hf i t
    · obtain ⟨i,hi⟩ := not_forall.mp hg
      have h₁ := single_le_sum (f := fun j => fail j t)
        (fun j _ => hf j t) (mem_univ i)
      rw [show fail i t = w t from ite_eq_right hi] at h₁
      split
      · exact (hw t).trans h₁
      · exact h₁
  · rw [sum_comm]
    have h₂ (i : I) : ∑ t, fail i t ≤ ε :=
      (WalshRank.product_rejection p hs i (good i)).le.trans (he i x y)
    simpa using sum_le_sum (s := univ) fun i _ => h₂ i

end Path
end PolylogExtractors

end

/-! ## Any event in a transcript at linear log rank -/

section

open Classical

namespace PolylogExtractors

namespace Path

open Finset

variable {n u v : ℕ}

/-- Sign test for a specified path, expanded over subsets of the tests. -/
private theorem fiber (a : Fin u → Prop) :
    (∑ s : Finset (Fin u), ∏ i ∈ s, sign (a i)) =
      if ∀ i, a i then (2:ℝ)^u else 0 := by
  have e : (univ : Finset (Fin u)).powerset = univ := by ext; simp
  have q := prod_one_add (f := fun i => sign (a i)) univ
  rw [e] at q
  rw [← q]
  split
  · next h => simp [sign, h, show (1:ℝ)+1 = 2 by norm_num]
  · next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (by simp [sign,hi])

theorem paths (a : Word u → Fin u → Prop) (w : Word u)
    (ha : ∀ i, w = i ↔ ∀ j, a i j) (B : Word u → Prop) :
    (∑ t : Word u × Finset (Fin u), sign (B t.1) / (2:ℝ)^u *
        ∏ j ∈ t.2, sign (a t.1 j)) = sign (B w) := by
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, fiber, ← ha, mul_ite, mul_zero]
  rw [Fintype.sum_ite_eq w]
  exact div_mul_cancel₀ _ (by positivity)

private theorem product (z : ℕ) {s : Finset (Fin u)} (a : Fin u → Word n → Word n → Prop)
    (h : ∀ j, Low (fun x y => sign (a j x y)) v) :
    WalshRank.PRank (fun x y => ∏ j ∈ s, sign (a j x y))
      ((2 * 2^v) ^ (66 * (2*u + (2*u+z)))) ((2:ℝ)^(2*u+z))⁻¹ := by
  let f : ↥s → WalshRank.Table n := fun j x y => sign (a j x y)
  have hs : ∀ j, WalshRank.IsSign (f j) := fun j x y => by
    unfold f sign
    split <;> simp
  have hcard : Fintype.card ↥s ≤ u := by simpa using s.card_le_univ
  obtain ⟨Ω, inst, p, M, hp, hsum, hM, he⟩ :=
    WalshRank.Product.product_rank n (2^v) (2*u+z) ↥s f (Nat.one_le_pow _ _ (by decide))
      hs (fun j => h j)
  refine ⟨Ω, inst, p, M, hp, hsum, ?_, ?_⟩
  · intro w
    refine (hM w).trans (Nat.pow_le_pow_right (by positivity) ?_)
    omega
  intro x y
  have e : (∏ i : s, f i x y) = ∏ j ∈ s, sign (a j x y) :=
    s.prod_attach (fun j => sign (a j x y))
  simpa only [e] using he x y

/-- Expanding the path indicator costs a factor of `2^(2*u)` in rank and error.
Choose precision `2*u+z` in each product to retain `z` bits of accuracy. -/
theorem event_rank (z : ℕ) {r : ℕ} {ε : ℝ}
    (a : Word u → Fin u → Word n → Word n → Prop) (A : Word n → Word n → Word u)
    (h : ∀ i j, Low (fun x y => sign (a i j x y)) v)
    (e : ∀ i x y, A x y = i ↔ ∀ j, a i j x y) (B : Word u → Prop)
    (rank : 2^(2*u) * (2 * 2^v)^(66 * (2*u + (2*u+z))) ≤ r)
    (err : 1 / (2:ℝ)^z ≤ ε) :
    EntryRank (fun x y => sign (B (A x y))) r ε := by
  let f := fun (t : Word u × Finset (Fin u)) (x y : Word n) =>
    ∏ j ∈ t.2, sign (a t.1 j x y)
  let c := fun (t : Word u × Finset (Fin u)) => sign (B t.1) / (2:ℝ)^u
  have hcard : Fintype.card (Word u × Finset (Fin u)) = 2^(2*u) := by
    simp [Word, two_mul, pow_add]
  have hf : (fun x y => sign (B (A x y))) = fun x y => ∑ t, c t * f t x y :=
    funext fun x => funext fun y =>
      (Path.paths (fun i j => a i j x y) (A x y) (fun i => e i x y) B).symm
  rw [hf]
  obtain ⟨Ω, inst, p, M, hp, hs, hM, he⟩ := Path.lincomb c f
    (fun t => Path.product z (s := t.2) (a t.1) (h t.1))
  refine ⟨Ω, inst, p, M, hp, hs, ?_, ?_⟩
  · intro w
    refine (hM w).trans ?_
    rw [hcard]
    exact rank
  intro x y
  refine (he x y).trans (le_trans ?_ err)
  rw [hcard, pow_add]
  push_cast
  field_simp
  exact le_rfl

private theorem budget (hu : 1 ≤ u) (v : ℕ) :
    2 ^ (2*u) * (2 * 2^v) ^ (66 * (2*u + (2*u+2))) ≤ 2 ^ (398*u*(v+1)) := by
  rw [show 2 * 2^v = 2^(v+1) by rw [pow_succ, mul_comm], ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  have h : 66 * (2*u + (2*u+2)) ≤ 396*u := by omega
  calc
    _ ≤ 2*u*(v+1) + (v+1) * (396*u) :=
      Nat.add_le_add (by nlinarith) (Nat.mul_le_mul_left _ h)
    _ = _ := by ring

end Path

/-- The explicit log rank bound for a Boolean decision on the transcript. -/
theorem Path.transcript (n u v : ℕ) (hu : 1 ≤ u)
    (a : Word u → Fin u → Word n → Word n → Prop) (A : Word n → Word n → Word u)
    (h : ∀ i j, Low (fun x y => sign (a i j x y)) v)
    (e : ∀ i x y, A x y = i ↔ ∀ j, a i j x y) (B : Word u → Prop) :
    Low (fun x y => sign (B (A x y))) (398*u*(v+1)) :=
  Path.event_rank 2 a A h e B (Path.budget hu v) (by norm_num)

end PolylogExtractors

end

/-! ## Closure under substitutions and intersections -/

section

open Classical

namespace PolylogExtractors

namespace Low

variable {X Y U V : Type} {v w : ℕ} {f : X → Y → ℝ}

/-- The same prediction meets any larger rank bound. -/
theorem mono (h : Low f v) (hw : v ≤ w) : Low f w := by
  obtain ⟨Ω,inst,p,M,hp,hs,hM,he⟩ := h
  exact ⟨Ω,inst,p,M,hp,hs,fun i => (hM i).trans
    (Nat.pow_le_pow_right (by decide) hw),he⟩

/-- Repeated rows or columns are allowed. -/
theorem pre [Finite Y] [Finite V] (h : Low f v) (a : U → X) (b : V → Y) :
    Low (fun x y => f (a x) (b y)) v := by
  obtain ⟨Ω,inst,p,M,hp,hs,hM,he⟩ := h
  exact ⟨Ω,inst,p,fun i => (M i).submatrix a b,hp,hs,
    fun i => ((M i).rank_submatrix_le a b).trans (hM i), fun x y => he (a x) (b y)⟩

variable {n : ℕ} {g : Word n → Word n → ℝ}

/-- A scalar factor costs no rank. -/
theorem scale (h : Low g v) (c : ℝ) : Low (fun x y => c * g x y) v := by
  obtain ⟨Ω,inst,p,M,hp,hs,hM,he⟩ := h
  let A : WalshRank.CM n := Matrix.of fun _ _ => (c : ℂ)
  refine ⟨Ω, inst, p, fun i => A.hadamard (M i), hp, hs, ?_, ?_⟩
  · exact fun i => (WalshRank.rank_hadamard_le _ _).trans
      ((Nat.mul_le_mul (WalshRank.rank_const_le _) (hM i)).trans (one_mul _).le)
  intro x y
  refine le_trans ?_ (he x y)
  refine Finset.sum_le_sum fun i _ => ?_
  change (if (c:ℂ) * M i x y = _ then _ else _) ≤ _
  rw [Complex.ofReal_mul]
  by_cases e : M i x y = ↑(g x y)
  · simp [e]
  rw [ite_eq_right e]
  split
  · exact hp i
  · exact le_rfl

theorem constant (n v : ℕ) (c : ℝ) : Low (fun (_ _ : Word n) => c) v := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => Matrix.of fun _ _ => (c:ℂ),
    fun _ => zero_le_one, by simp, ?_, ?_⟩
  · exact fun _ => (WalshRank.rank_const_le _).trans (Nat.one_le_pow _ _ (by decide))
  · intro x y
    simp

private theorem encode (P : Prop) : ((if P then 0 else 1 : ZMod 2) = 0) ↔ P := by
  split <;> simp_all

/-- A test of one answer of a predicate. -/
theorem answer (P : Word n → Word n → Prop) (h : Low (fun x y => sign (P x y)) v)
    (b : ZMod 2) :
    Low (fun x y => sign ((if P x y then 0 else 1 : ZMod 2) = b)) v := by
  rcases (show ∀ i : ZMod 2, i = 0 ∨ i = 1 by decide) b with rfl|rfl
  · simpa only [encode] using h
  · have e : (fun x y => sign ((if P x y then 0 else 1 : ZMod 2) = 1)) =
        (fun x y => (-1) * sign (P x y)) := by
      funext x y
      by_cases h₁ : P x y <;> simp [sign, h₁]
    rw [e]
    exact h.scale _

/-- The explicit transcript bound also covers an empty intersection. -/
theorem intersections_bound (n u v : ℕ) (P : Fin u → Word n → Word n → Prop)
    (h : ∀ j, Low (fun x y => sign (P j x y)) v) :
    Low (fun x y => sign (∀ j, P j x y)) (398*u*(v+1)) := by
  by_cases hu : 1 ≤ u
  · let A : Word n → Word n → Word u := fun x y j => if P j x y then 0 else 1
    have H := Path.transcript n u v hu (fun i j x y => A x y j = i j) A
      (fun i j => answer _ (h j) (i j)) (fun _ _ _ => funext_iff) (· = 0)
    have he (x y : Word n) : A x y = 0 ↔ ∀ j, P j x y := by
      simp only [funext_iff, A, Pi.zero_apply, encode]
    simpa only [he] using H
  · obtain rfl : u = 0 := by omega
    simpa [sign] using constant n (398*0*(v+1)) 1

end Low

end PolylogExtractors

end

/-! ## A spread label and the entropy cost of every quotient -/

section

open Classical

namespace PolylogExtractors

namespace Flat

open Finset ApproximateDuality

variable {X : Type} [Fintype X] {m N p : ℕ} {α : ℝ}

/-- A spread bound pays for the entire quotient after scaling by 1/α. -/
theorem cost_le (μ : Law X) (a : X → Word m)
    (ha : 0 < α) (hs : Spread μ.mass a α) (B : AddSubgroup (Word m)) :
    (m:ℝ) ≤ logSize B + α⁻¹ * collision (imageLaw μ a) B := by
  let b : ℝ := (Nat.card B : ℝ) / (2:ℝ)^m
  have hB : (0:ℝ) < Nat.card B := by exact_mod_cast Nat.card_pos
  have hb : 0 < b := div_pos hB (by positivity)
  have hh := collision_of_atom_bound (imageLaw μ a) B (b ^ α)
    (fun w => by rw [cosetMass_imageLaw]; exact hs B w)
  have hb' : bits (b ^ α) = α * (logSize B - m) := by
    have he : bits b = logSize B - m := by
      unfold b logSize
      rw [bits_div hB (by positivity), bits_two_pow]
    rw [← he]
    unfold bits
    rw [Real.log_rpow hb]
    ring
  rw [hb'] at hh
  rw [← sub_le_iff_le_add', inv_mul_eq_div, le_div_iff₀ ha]
  linarith

/-- The direct sum law on the original sources is exactly repeated
    convolution of a one-element list of image laws. -/
theorem repeated (μ : Law X) (a : X → Word m) (p : ℕ) (z : Word m) :
    (∑ x : Fin p → X, if ∑ i, a (x i) = z then ∏ i, μ.mass (x i) else 0) =
      repeatedMass (fun _ : Fin 1 => imageLaw μ a) p z := by
  have e := sum_prod_imageLaw_mul a (fun _ : Fin p => μ)
    (fun v => if ∑ i, v i = z then (1:ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at e
  unfold repeatedMass
  simp only [sumMass_fin_one]
  exact e.symm

end Flat

end PolylogExtractors

end

/-! ## Almost uniform sums of spread labels -/

section

open Classical

namespace PolylogExtractors

namespace Flat

open Finset ApproximateDuality

variable {X : Type} [Fintype X] {m N p : ℕ} {α : ℝ}

/-- A logarithmic number of repetitions leaves at most one bit
    of entropy loss, uniformly over the ambient dimension. -/
theorem repetitions {A : ℝ} (hA : 1 ≤ A) (ha : 0 < α)
    (hm : 1 ≤ m) (hmN : m ≤ N)
    (hp : ((bits A + 1) * (2:ℝ)^A) * Real.logb 2 (2*N:ℝ) / α ≤ p) :
    1 ≤ p ∧ A * (2:ℝ)^(-(p:ℝ) / ((2:ℝ)^A * α⁻¹)) ≤ 1 / m := by
  have hA' : 0 < A := by linarith
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (hm.trans hmN)
  have hn : (0:ℝ) < N := by linarith
  have hL : 1 ≤ bits (2*N) := one_le_bits (by linarith)
  have h₀ := bits_nonneg hA
  have he : (0:ℝ) < (2:ℝ)^A := by positivity
  have h₁ : 0 < (p:ℝ) := lt_of_lt_of_le
    (div_pos (mul_pos (mul_pos (by linarith) he) (by exact lt_of_lt_of_le one_pos hL)) ha) hp
  refine ⟨by exact_mod_cast h₁, ?_⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hmn : (m:ℝ) ≤ N := by exact_mod_cast hmN
  have h₂ := bits_le_bits hm' (hmn.trans (show (N:ℝ) ≤ 2*N by linarith))
  have hc : bits (A*m) ≤ (p:ℝ) / ((2:ℝ)^A * α⁻¹) := by
    rw [bits_mul hA'.ne' hm'.ne', le_div_iff₀ (by positivity)]
    change (bits A + 1) * 2^A * bits (2*N) / α ≤ (p:ℝ) at hp
    refine le_trans ?_ hp
    rw [div_eq_mul_inv]
    calc
      _ ≤ (bits A + 1) * bits (2*N) * (2^A * α⁻¹) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  rw [le_div_iff₀ hm', mul_right_comm]
  have hpo := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) (neg_le_neg hc)
  rw [two_rpow_neg_bits (by positivity), ← neg_div] at hpo
  exact (mul_le_mul_of_nonneg_left hpo (by positivity : 0 ≤ A * (m:ℝ))).trans
    (by rw [mul_inv_cancel₀ (by positivity)])

end Flat

end PolylogExtractors

end

/-! ## The correlation threshold for the partition -/

section

open Classical

namespace PolylogExtractors

namespace Boxes

open Finset

variable {X Y : Type} {μ : X → ℝ} {ν : Y → ℝ} {s u : Finset X} {t v : Finset Y}
  {n k N b h ℓ : ℕ} {α δ d q : ℝ}

open ApproximateDuality

theorem criterion {γ c : ℝ} {p m : ℕ} (hp : 2 ≤ p)
    (hb : γ ^ (p^2) ≤ 4 * (2:ℝ) ^ ((p:ℝ)^2 - c*m/((ℓ:ℝ)+1)^2))
    (ht : ((h:ℝ)+3) * ((ℓ:ℝ)+1)^2 * (p:ℝ)^2 ≤ c*m) :
    γ ≤ 1/(2:ℝ)^h/2 := by
  have hs : (2:ℝ) ≤ (p:ℝ)^2 := by
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  have hl : ((h:ℝ)+3) * (p:ℝ)^2 ≤ c*m/((ℓ:ℝ)+1)^2 := by
    rw [le_div_iff₀ (by positivity), mul_right_comm]
    exact ht
  apply le_of_pow_le_pow_left₀ (by positivity : p^2 ≠ 0) (by positivity)
  refine hb.trans ?_
  rw [show (4:ℝ) = (2:ℝ)^(2:ℝ) by norm_num, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  have he : (1:ℝ)/2^h/2 = (2:ℝ)^(-((h:ℝ)+1)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_natCast, Real.rpow_one]
    field_simp
  rw [he, ← Real.rpow_mul_natCast (by norm_num)]
  push_cast
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  linarith

end Boxes
end PolylogExtractors

end
