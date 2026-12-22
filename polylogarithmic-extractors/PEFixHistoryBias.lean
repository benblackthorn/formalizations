module

public import PEAvoidKernel

public section
noncomputable section

/-! # A truncated word metric on frequencies -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
variable {M n m J : ℕ} {S : Finset (Word M)} {x y : Word M}

/-- The word `x` is a sum of exactly n elements of S, allowing repetitions. -/
@[expose] def SumOf (S : Finset (Word M)) (n : ℕ) (x : Word M) :=
  ∃ a : Fin n → Word M, (∀ i, a i ∈ S) ∧ ∑ i, a i = x

theorem SumOf.join (h : SumOf S n x) (g : SumOf S m y) :
    SumOf S (n+m) (x+y) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  refine ⟨Fin.append a b, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using ha j
    · simpa using hb j
  · rw [Fin.sum_univ_add]
    simp

theorem SumOf.pad (h : SumOf S n x) (hs : 0 ∈ S) (hJ : n ≤ J) : SumOf S J x := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hJ
  have z : SumOf S u 0 := ⟨fun _ => 0, fun _ => hs, sum_const_zero⟩
  simpa using h.join z

private theorem finite_cost (J : ℕ) (S : Finset (Word M)) (x : Word M) :
    ∃ n : ℕ, J < n ∨ SumOf S n x := ⟨J+1,Or.inl (Nat.lt_succ_self J)⟩

/-- Least summand count from S up to J, with fallback J + 1. -/
def cost (J : ℕ) (S : Finset (Word M)) (x : Word M) := Nat.find (finite_cost J S x)

theorem cheap (h : SumOf S n x) : cost J S x ≤ n :=
  Nat.find_min' _ (Or.inr h)

theorem uses (hc : cost J S x ≤ n) (hj : n ≤ J) (hs : 0 ∈ S) : SumOf S n x := by
  have he : SumOf S (cost J S x) x :=
    (Nat.find_spec (finite_cost J S x)).resolve_left (not_lt.mpr (hc.trans hj))
  exact he.pad hs hc

theorem unit (h : x ∈ S) : cost J S x ≤ 1 :=
  cheap ⟨fun _ => x,fun _ => h,by simp⟩

theorem triangle (J : ℕ) (S : Finset (Word M)) : Thick.Triangle (cost J S) := by
  refine ⟨Nat.eq_zero_of_le_zero (cheap ⟨fun _ => 0, fun i => Fin.elim0 i, by simp⟩),?_⟩
  intro x y
  apply Nat.find_min'
  rcases Nat.find_spec (finite_cost J S x) with h|h
  · exact Or.inl (h.trans_le (Nat.le_add_right _ _))
  rcases Nat.find_spec (finite_cost J S y) with e|e
  · exact Or.inl (e.trans_le (Nat.le_add_left _ _))
  exact Or.inr (h.join e)

end PolylogExtractors.Comparison

end

/-! ## A linear history costs no Fourier mass -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

private theorem pin (Q : Word n →ₗ[𝔽] Word m) (t : Word m) (x a : Word n) :
    (if Q x = t then phase a x else 0) =
    avg (fun b => phase (a + Flat.transpose Q b) x * phase b t) := by
  have eq := inversion (fun w => if w = t then (1:ℝ) else 0) (Q x)
  have hh (b : Word m) : hat (fun w => if w = t then 1 else 0) b =
      phase b t / (Fintype.card (Word m) : ℝ) := by
    simp [hat, avg, ite_mul]
  simp only [hh, div_mul_eq_mul_div, ← sum_div, Flat.transpose_eval] at eq
  simp only [Fourier.add, mul_assoc, Avg.cmul]
  simp only [avg, mul_comm _ (phase _ t)]
  rw [← eq]
  simp

theorem Excludes.pin (e : Excludes S h μ U) (Q : Word n →ₗ[𝔽] Word m) (t : Word m)
    (a : Word n) (u : X → ℝ) (v : Y → ℝ) (hu : Weight u) (hv : Weight v)
    (ha : ∀ x y, μ x y ≠ 0 → u x ≠ 0 → v y ≠ 0 → ∀ b, a + Flat.transpose Q b ∉ S x) :
    |∑ x, ∑ y, μ x y * u x * v y * (if Q (U x y) = t then phase a (U x y) else 0)| ≤
       1/(2:ℝ)^h := by
  simp_rw [Comparison.pin, ← Avg.cmul, ← Avg.sum]
  refine (Avg.abs_le _).trans (Avg.le fun b => ?_)
  simp only [← mul_assoc, ← sum_mul]
  rw [abs_mul, Fourier.abs_phase, mul_one]
  refine le_trans (le_of_eq (congrArg abs ?_)) (e (a + Flat.transpose Q b) u v hu hv)
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split
  next h =>
    by_cases p : μ x y = 0
    · rw [p,zero_mul,zero_mul,zero_mul]
    by_cases q : u x = 0
    · rw [q,mul_zero,zero_mul,zero_mul]
    have : v y = 0 := Classical.byContradiction fun k => ha x y p q k b h
    rw [this,mul_zero,zero_mul]
  · rfl

end PolylogExtractors.Comparison

end

/-! ## Two local factors on each answer frequency -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

/-- Each Walsh coefficient factors into bounded weights on the two input spaces. -/
@[expose] def Separated (f : X → Y → Word d → ℝ) :=
  ∀ a : Word d, ∃ u : X → ℝ, ∃ v : Y → ℝ,
    Weight u ∧ Weight v ∧ ∀ x y, hat (f x y) a = u x * v y

theorem Separated.right {f : Y → Word d → ℝ} (hf : ∀ y, Weight (f y))
    {u : X → ℝ} (hu : Weight u) :
    Separated (fun x y z => u x * f y z) := by
  intro a
  refine ⟨u, fun y => hat (f y) a, hu, fun y => hat_abs (hf y) a, ?_⟩
  intro x y
  simp only [hat, mul_assoc, Avg.cmul]

theorem hat_zero {f : Word d → ℝ} (h : ∑ z, f z = 0) : hat f 0 = 0 := by
  simp [hat, phase, sign, avg, h]

end PolylogExtractors.Comparison

end

/-! ## Transferring a single centered answer -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

/-- Each nonzero coefficient avoids the bad set even after translating
by an arbitrary history frequency. The zero coefficient vanishes. -/
theorem Excludes.center (e : Excludes S h μ U) (Q : Word n →ₗ[𝔽] Word m)
    (t : Word m) (Z : Word n →ₗ[𝔽] Word d)
    {f : X → Y → Word d → ℝ} (hf : Separated f)
    (hc : ∀ x y, ∑ z, f x y z = 0)
    (hs : ∀ x y, μ x y ≠ 0 → (∃ z, f x y z ≠ 0) →
      ∀ a, a ≠ 0 → ∀ b, Flat.transpose Z a + Flat.transpose Q b ∉ S x) :
    |∑ x, ∑ y, if Q (U x y) = t then μ x y * f x y (Z (U x y)) else 0| ≤
      (2:ℝ)^d * (1/2^h) := by
  let term (a : Word d) (x : X) (y : Y) :=
    μ x y * hat (f x y) a *
      (if Q (U x y) = t then phase (Flat.transpose Z a) (U x y) else 0)
  have hw (a : Word d) : |∑ x, ∑ y, term a x y| ≤ 1/(2:ℝ)^h := by
    obtain ⟨u,v,hu,hv,hw⟩ := hf a
    simp only [term, hw, ← mul_assoc]
    apply e.pin Q t (Flat.transpose Z a) u v hu hv
    intro x y hxy hx hy
    have hn : hat (f x y) a ≠ 0 := by rw [hw]; exact mul_ne_zero hx hy
    have hne : ∃ z, f x y z ≠ 0 := by
      by_contra! h0
      apply hn
      simp [hat,h0,Avg.czero]
    refine hs x y hxy hne a ?_
    rintro rfl
    exact hn (hat_zero (hc x y))
  have he (x : X) (y : Y) :
      (if Q (U x y) = t then μ x y * f x y (Z (U x y)) else 0) =
        ∑ a, term a x y := by
    rw [inversion (f x y)]
    by_cases he : Q (U x y) = t <;>
      simp only [he, ↓reduceIte, term, Flat.transpose_eval, mul_sum,
        mul_assoc, mul_zero, sum_const_zero]
  simp_rw [he, sum_comm (s := (univ : Finset Y)) (t := (univ : Finset (Word d)))]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => hw a).trans ?_)
  simp

end PolylogExtractors.Comparison

end

/-! ## Preserving separation on each rectangle -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}
variable {ι : Type} [Fintype ι]
omit [Fintype X] [Fintype Y] in
theorem Separated.gate {f : X → Y → Word d → ℝ} (h : Separated f) (A : X → Prop)
    (B : Y → Prop) :
    Separated (fun x y a => if A x ∧ B y then f x y a else 0) := by
  intro a
  obtain ⟨u,v,hu,hv,he⟩ := h a
  refine ⟨fun x => if A x then u x else 0, fun y => if B y then v y else 0,
    fun x => ?_, fun y => ?_, ?_⟩
  · by_cases h : A x <;> simp [h,hu x]
  · by_cases h : B y <;> simp [h,hv y]
  intro x y
  have hz : hat (fun _ : Word d => 0) a = 0 := by simp [hat,Avg.czero]
  by_cases hx : A x <;> by_cases hy : B y <;> simp [hx,hy,he,hz]

theorem Log.collect_terms (L : Log U ι m) (t : ι → X → Y → ℝ)
    (c : ℝ) (ht : ∀ i, |∑ x, ∑ y, if L.atPair x y = i then t i x y else 0| ≤ c) :
    |∑ x, ∑ y, t (L.atPair x y) x y| ≤ Fintype.card ι * c := by
  have e (x : X) (y : Y) : t (L.atPair x y) x y =
      ∑ i, if L.atPair x y = i then t i x y else 0 := by simp
  simp_rw [e,sum_comm (s := (univ : Finset Y)) (t := (univ : Finset ι))]
  rw [sum_comm]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ht i).trans (by simp))

end PolylogExtractors.Comparison

end

/-! ## Transfer after an adaptive history -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}
variable {ι : Type} [Fintype ι]
/-- All characters of the response remain outside the exceptional set
after adding any history character, except the constant character. -/
@[expose] def ClearAt (Z : Word n →ₗ[𝔽] Word d) (B : Submodule 𝔽 (Word n))
    (s : Finset (Word n)) :=
  ∀ a, ∀ b ∈ B, Flat.transpose Z a + b ∈ s → a = 0

theorem Log.transfer (L : Log U ι m) (e : Excludes S h μ U)
    (Z : ι → Word n →ₗ[𝔽] Word d) (f : ι → X → Y → Word d → ℝ)
    (hf : ∀ i, Separated (f i)) (hc : ∀ i x y, ∑ z, f i x y z = 0)
    (hs : ∀ i x y, μ x y ≠ 0 → (∃ z, f i x y z ≠ 0) →
       ClearAt (Z i) (rows (L.map i)) (S x)) :
    |∑ x, ∑ y, μ x y * f (L.atPair x y) x y (Z (L.atPair x y) (U x y))| ≤
      Fintype.card ι * ((2:ℝ)^d * (1/2^h)) := by
  refine L.collect_terms (fun i x y => μ x y * f i x y (Z i (U x y))) _ fun i => ?_
  have hg := (hf i).gate (L.left i) (L.right i)
  refine le_trans (le_of_eq ?_) (e.center (L.map i) (L.value i) (Z i) hg ?_ ?_)
  · apply congrArg abs
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [L.fiber]
    by_cases ha : L.left i x <;> by_cases hb : L.right i y <;> simp [ha,hb]
  · intro x y
    by_cases ha : L.left i x ∧ L.right i y <;> simp [ha,hc]
  · rintro x y hm ⟨z,hz⟩ a ha b hb
    have hn : f i x y z ≠ 0 := fun h0 => hz (by simp [h0])
    exact ha (hs i x y hm ⟨z,hn⟩ a _ ⟨b,rfl⟩ hb)

end PolylogExtractors.Comparison

end

/-! ## Mass of an excluded event -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

/-- Sum the pair weights over the event `E`. -/
@[expose] def mass (μ : X → Y → ℝ) (E : X → Y → Prop) :=
  ∑ x, ∑ y, if E x y then μ x y else 0

/-- Total weight of the table over all input pairs. -/
@[expose] def total (μ : X → Y → ℝ) := ∑ x, ∑ y, μ x y

theorem mass_mono (hp : ∀ x y, 0 ≤ μ x y) {A B : X → Y → Prop}
    (h : ∀ x y, μ x y ≠ 0 → A x y → B x y) : mass μ A ≤ mass μ B := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hm : μ x y = 0
  · simp [hm]
  by_cases ha : A x y
  · simp [ha,h x y hm ha]
  rw [ite_eq_right ha]
  split <;> simp [hp x y]

theorem mass_charge (hp : ∀ x y, 0 ≤ μ x y) {A B C : X → Y → Prop}
    (h : ∀ x y, μ x y ≠ 0 → A x y → B x y ∨ C x y) :
    mass μ A ≤ mass μ B + mass μ C := by
  simp only [mass,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hm : μ x y = 0
  · simp [hm]
  have hh := h x y hm
  have hμ := hp x y
  split_ifs <;> first | linarith only [hμ] | tauto

theorem mass_score {E : X → Y → Prop} {f : X → Y → ℝ}
    (hf : ∀ x y, |f x y| ≤ μ x y) :
    |∑ x, ∑ y, f x y| ≤
      |∑ x, ∑ y, if E x y then f x y else 0| + mass μ (fun x y => ¬ E x y) := by
  let t (x : X) (y : Y) := if E x y then f x y else 0
  have he : (∑ x, ∑ y, f x y) =
      (∑ x, ∑ y, t x y) + (∑ x, ∑ y, (f x y - t x y)) := by
    simp only [sum_sub_distrib, add_sub_cancel]
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_))
  by_cases h : E x y <;> simp [h,t,hf x y]

end PolylogExtractors.Comparison

end

/-! ## A centered bad-key indicator -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

/-- Probability that a uniform d-bit word lies in D. -/
@[expose] def density (D : Finset (Word d)) : ℝ := D.card/(2:ℝ)^d

/-- Membership indicator of D centered by its uniform density. -/
@[expose] def bias (D : Finset (Word d)) (a : Word d) :=
  (if a ∈ D then (1:ℝ) else 0) - density D

theorem density_bound {D : Finset (Word d)} {H k : ℕ}
    (h : D.card * 2^H ≤ k*2^d) : density D ≤ (k:ℝ)/(2:ℝ)^H := by
  unfold density
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem bias_le (D : Finset (Word d)) : Weight (bias D) := by
  have h : D.card ≤ 2^d := by simpa using D.card_le_univ
  have hu := density_bound (k := 1) (H := 0) (D := D) (by simpa using h)
  have hv : 0 ≤ density D := by unfold density; positivity
  norm_num at hu
  intro z
  rw [bias, abs_le]
  split <;> constructor <;> linarith

theorem bias_sum (D : Finset (Word d)) : ∑ a, bias D a = 0 := by
  simp only [bias, sum_sub_distrib]
  have e : ∑ a, (if a ∈ D then (1:ℝ) else 0) = D.card := by simp
  rw [e,sum_const,card_univ, nsmul_eq_mul,density]
  simp
  field_simp
  simp

theorem bias_empty (x : Word d) : bias ∅ x = 0 := by simp [bias, density]

end PolylogExtractors.Comparison

end
