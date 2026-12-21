module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import PEStoryPrices

public section
noncomputable section

/-! # Separating off the common kernel -/

section

open Classical

namespace PolylogExtractors.AdviceLift

open Finset History Shift

variable {m n l t p d a b r k : ℕ}

/-- Equal mass on the allowed translations. -/
@[expose] def even {X : Type} [Fintype X] (_ : X) : ℝ := 1 / (Fintype.card X : ℝ)

theorem normalized (X : Type) [Fintype X] [Nonempty X] : Source (even (X := X)) 0 := by
  apply source_zero (fun _ => by unfold even; positivity)
  simp only [even,sum_const,card_univ,nsmul_eq_mul]
  exact mul_one_div_cancel (by positivity)

theorem fair_zero (m : ℕ) : Source (fair m) 0 := by
  rw [show fair m = (even (X := Word m)) by funext x; simp only [even,fair,TV.card_real]]
  exact normalized _

theorem onto {V : Word m → Word l} (h : ∀ x, marginalLaw (fair m) V x = fair l x) :
    Function.Surjective V := by
  intro x
  by_contra z
  push Not at z
  have b := h x
  simp only [marginalLaw,z,↓reduceIte,sum_const_zero] at b
  exact (show 0 < fair l x by unfold fair; positivity).ne b

variable (W : AddSubgroup (Word m))

end PolylogExtractors.AdviceLift

end

/-! ## A fresh copy of a uniform word and its affine shadow -/

section

open Classical

namespace PolylogExtractors.AdviceLift

open Finset History Shift

variable {m n l t p d a b r k : ℕ}

theorem cap {V : Word m → Word l} (h : Plain V) (sur : Function.Surjective V) :
    Source (mass (fair m) V) l := by
  have hw := fair_zero m
  refine ⟨mass_nn hw.1 _,(mass_sum _ _).trans hw.2.1,fun y => ?_⟩
  have a := (h.free sur).rich.mass (A := univ) (fun _ _ _ _ => mem_univ _) {y}
    (δ := 1/2^l) (by
      rw [Nat.card_eq_fintype_card,TV.card_real,card_singleton,Nat.cast_one,pow_zero,mul_one]
      exact (mul_one_div_cancel (by positivity)).ge)

  simp only [mem_singleton,card_univ,TV.card_real] at a
  unfold mass marginalLaw fair
  refine le_trans (le_of_eq (show _ = ∑ x ∈ univ.filter (fun x => V x = y),
    1 / (2:ℝ)^m from ?_)) ?_
  · rw [sum_filter]
    exact sum_congr rfl fun _ _ => by split_ifs <;> rfl
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
    div_le_iff₀ (by positivity),mul_comm (1/(2:ℝ)^l)]
  exact a

theorem uniform {V : Word m → Word l} (h : Plain V) (sur : Function.Surjective V) :
    ∀ x, marginalLaw (fair m) V x = fair l x := by
  have hl := cap h sur
  have same : mass (fair m) V = fair l := by
    by_contra z
    obtain ⟨x,hx⟩ := Function.ne_iff.mp z
    have d := sum_lt_sum (s := univ) (g := fair l) (fun y _ => hl.2.2 y)
      ⟨x,mem_univ _,lt_of_le_of_ne (hl.2.2 x) hx⟩
    rw [hl.2.1,(fair_zero l).2.1] at d
    exact lt_irrefl _ d
  exact fun x => congrFun same x

theorem window_affine {V : Word m → Word l} (h : AffineWord V) (d : ℕ) :
    AffineWord (fun x => window d 0 (V x)) := by
  let L : Word l →ₗ[ZMod 2] Word d :=
    ⟨⟨window d 0,(fun x y => Window.add x y d 0)⟩,by
      intro c x
      rcases Bit.cases c with rfl|rfl
      · simp only [RingHom.id_apply,zero_smul]
        ext; simp [window,digit]
      · simp⟩
  obtain ⟨A,b,f⟩ := h
  exact ⟨L.comp A,L b,fun z => (congrArg (window d 0) (f z)).trans (Window.add _ _ _ _)⟩

end PolylogExtractors.AdviceLift

end

/-! ## Almost uniform labels from a linear projection -/

section

namespace PolylogExtractors.Lift

open Classical Finset
local notation "𝔽" => ZMod 2

/-- Evaluation on the difference is onto. One nonzero coordinate suffices
to send that difference to any prescribed label. -/
private theorem collision {n m s : ℕ} (e : Word s ≃ₗ[𝔽] (Word n →ₗ[𝔽] Word m))
    {x y : Word n} (hxy : x ≠ y) :
    avg (fun r => if e r x = e r y then 1 else 0) = 1/(2:ℝ)^m := by
  let V (r : Word s) := e r (x - y)
  have plain : Shift.Plain V := by
    intro r t
    simp only [V, map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply, sub_zero]
  have onto : Function.Surjective V := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hxy)
    have bit : (x - y) i = 1 := (Bit.cases _).resolve_left hi
    let p : Word n →ₗ[𝔽] 𝔽 := LinearMap.proj i
    intro z
    obtain ⟨r, hr⟩ := e.surjective (p.smulRight z)
    refine ⟨r, ?_⟩
    unfold V
    rw [hr, LinearMap.smulRight_apply, show p (x - y) = 1 from bit, one_smul]
  rw [← Bit.fair_avg]
  simpa [marginalLaw, V, map_sub, sub_eq_zero, fair, mul_ite] using
    AdviceLift.uniform plain onto 0

/-- A single linear map controls the error at every label. -/
theorem project {n m D : ℕ} (μ : Word n → ℝ) (h : Source μ (2*m + 2*D)) :
    ∃ L : Word n →ₗ[𝔽] Word m, ∀ z,
      |marginalLaw μ L z - fair m z| ≤ 1/(2:ℝ)^(m+D) := by
  let e := (Module.finBasis 𝔽 (Word n →ₗ[𝔽] Word m)).equivFun.symm
  have bound := Readout.mean_deviation_sq (E := fun r x => e r x) (δ := 0) h
    le_rfl (fun _ _ hxy => by rw [collision e hxy, add_zero])
  rw [add_zero] at bound
  obtain ⟨r, hr⟩ := Avg.below (fun r => ∑ z, (marginalLaw μ (e r) z - 1/2^m)^2)
  refine ⟨e r, fun z => abs_le_of_sq_le_sq ?_ (by positivity)⟩
  rw [one_div_pow, ← pow_mul, Nat.mul_comm (m+D), Nat.mul_add]
  exact le_trans (single_le_sum (f := fun w => (marginalLaw μ (e r) w - fair m w)^2)
    (fun _ _ => sq_nonneg _) (mem_univ z)) (hr.trans bound)

end PolylogExtractors.Lift

end

/-! ## A linear projection within small total variation of uniform -/

section

namespace PolylogExtractors.Lift

open Classical Finset
local notation "𝔽" => ZMod 2

variable {m t d : ℕ}

/-- A missing value would translate the entire image into its complement. -/
private theorem projection_onto (p : Word m → ℝ) (L : Word m →ₗ[𝔽] Word t)
    (h : (∑ z, |marginalLaw p L z - fair t z|) ≤ 1/4) : Function.Surjective L := by
  intro u
  by_contra hu
  let e := fun z => |marginalLaw p L z - fair t z|
  have miss (z) (hz : ∀ x, L x ≠ z) : e z = 1/(2:ℝ)^t := by
    have zero : marginalLaw p L z = 0 := sum_eq_zero fun x _ => ite_eq_right (hz x)
    unfold e
    rw [zero, zero_sub, abs_neg, abs_of_nonneg (by unfold fair; positivity)]
    rfl
  have pair (z : Word t) : 1/(2:ℝ)^t ≤ e z + e (z + u) := by
    by_cases hz : ∃ x, L x = z
    · obtain ⟨x, rfl⟩ := hz
      have hx (y) : L y ≠ L x + u := fun hy => hu ⟨y-x, by rw [map_sub, hy, add_sub_cancel_left]⟩
      rw [miss _ hx]
      exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [miss _ (fun x hx => hz ⟨x,hx⟩)]
      exact le_add_of_nonneg_right (abs_nonneg _)
  have bound := sum_le_sum (s := univ) fun z _ => pair z
  have card : (Fintype.card (Word t) : ℝ) = 2^t := by simp [Word, ZMod.card]
  have shift : (∑ z, e (z + u)) = ∑ z, e z := Equiv.sum_comp (Equiv.addRight u) e
  rw [sum_const, card_univ, nsmul_eq_mul, card, mul_one_div, div_self (by positivity),
    sum_add_distrib, shift] at bound
  change (∑ z, e z) ≤ 1/4 at h
  linarith only [bound, h]

/-- Summing the deviations by Cauchy–Schwarz costs t output bits in the
    entropy requirement. This allows a projection longer than half the input. -/
theorem surplus_project (p : Word m → ℝ) (hp : Source p (t + 2*d)) (hd : 2 ≤ d) :
    ∃ L : Word m →ₗ[𝔽] Word t, Function.Surjective L ∧
      (∑ z, |marginalLaw p L z - fair t z|) ≤ 1/(2:ℝ)^d := by
  let e := (Module.finBasis 𝔽 (Word m →ₗ[𝔽] Word t)).equivFun.symm
  have mean := Readout.mean_deviation_sq (E := fun r x => e r x) (δ := 0) hp
    le_rfl (fun _ _ hxy => by rw [collision e hxy, add_zero])
  rw [add_zero] at mean
  obtain ⟨r, hr⟩ := Avg.below (fun r => ∑ z, (marginalLaw p (e r) z - 1/2^t)^2)
  have card : (Fintype.card (Word t) : ℝ) = 2^t := by simp [Word, ZMod.card]
  have cauchy := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ))
    (fun z => |marginalLaw p (e r) z - fair t z|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
    sq_abs, card, fair] at cauchy
  have bound : (∑ z, |marginalLaw p (e r) z - fair t z|) ≤ 1/(2:ℝ)^d := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (cauchy.trans (mul_le_mul_of_nonneg_left (hr.trans mean) (by positivity))).trans_eq ?_
    rw [pow_add, Nat.mul_comm 2 d, pow_mul, ← mul_div_assoc,
      mul_div_mul_left _ _ (by positivity), div_pow, one_pow]
  refine ⟨e r, projection_onto _ _ (bound.trans ?_), bound⟩
  exact one_div_le_one_div_of_le (by norm_num)
    ((show (4:ℝ) ≤ 2^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hd))

end PolylogExtractors.Lift

end

/-! ## Representatives for a projection with small total variation -/

section

namespace PolylogExtractors.Lift

open Classical Finset

/-- Optimize over pairs of an input row and a label. Every original pair
    is feasible at its projected value. Other pairs supply representatives
    even when the original label law misses a projected value. -/
theorem surplus_rows {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
    (μ : X → ℝ) (a : X → U) (hμ : Source μ 0)
    (L : U → V) (hL : Function.Surjective L) (f : X × U → ℝ) :
    ∃ r : V → X × U, (∀ j, L (r j).2 = j) ∧
      (∑ x, μ x * f (x,a x)) ≤ ∑ j, marginalLaw (marginalLaw μ a) L j * f (r j) := by
  let fiber (j : V) := univ.filter fun x : X × U => L x.2 = j
  have ne (j : V) : (fiber j).Nonempty := by
    obtain ⟨x, _⟩ := nonempty_of_sum_ne_zero (show (∑ x, μ x) ≠ 0 by rw [hμ.2.1]; norm_num)
    obtain ⟨z,hz⟩ := hL j
    exact ⟨(x,z), mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  obtain ⟨r,hr⟩ := Classical.skolem.mp fun j => exists_max_image (fiber j) f (ne j)
  refine ⟨r,fun j => (mem_filter.mp (hr j).1).2,?_⟩
  let g := fun j => f (r j)
  calc
    _ ≤ ∑ x, μ x * g (L (a x)) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hμ.1 x)
      exact (hr (L (a x))).2 (x,a x) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    _ = _ := (Compression.moved μ a (fun z => g (L z))).trans
      (Compression.moved (marginalLaw μ a) L g)

/-- The cost of replacing the projected law by uniform is charged on
    the bounded score, even at labels outside the support. -/
theorem surplus_uniform {t d : ℕ} (p g : Word t → ℝ) {R : ℝ}
    (htv : (∑ z, |p z - fair t z|) ≤ 1/(2:ℝ)^d)
    (hR : 0 ≤ R) (hg : ∀ z, |g z| ≤ R) :
    (∑ z, p z * g z) ≤ avg g + R/(2:ℝ)^d := by
  calc
    _ ≤ ∑ j, (fair t j * g j + |p j - fair t j| * R) := by
      refine sum_le_sum fun j _ => sub_le_iff_le_add'.mp ?_
      rw [← sub_mul]
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hg j) (abs_nonneg _)
    _ ≤ _ := by
      have first : (∑ z, fair t z * g z) = avg g := by
        have card : (Fintype.card (Word t) : ℝ) = 2^t := by simp [Word, ZMod.card]
        simp only [fair, avg, card, one_div_mul_eq_div, ← sum_div]
      rw [sum_add_distrib, first, ← sum_mul]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right htv hR).trans_eq
        (one_div_mul_eq_div _ _))

end PolylogExtractors.Lift

end

/-! ## Bounding a row score after the first projection -/

section

namespace PolylogExtractors.Lift

open Classical Finset
local notation "𝔽" => ZMod 2

private theorem label_source_at {X U : Type} [Fintype X] [Fintype U]
    {μ : X → ℝ} {a : X → U} {k : ℕ}
    (hμ : Source μ 0) (ha : ∀ z, marginalLaw μ a z ≤ 1/(2:ℝ)^k) :
    Source (marginalLaw μ a) k := by
  refine ⟨fun _ => sum_nonneg fun x _ => ite_nonneg (hμ.1 x) le_rfl, ?_, ha⟩
  unfold marginalLaw
  rw [sum_comm]
  simp [hμ.2.1]

theorem surplus_first {X : Type} [Fintype X] {m t d : ℕ} (μ : X → ℝ) (a : X → Word m)
    (hμ : Source μ 0) (hd : 2 ≤ d)
    (ha : ∀ z, marginalLaw μ a z ≤ 1/(2:ℝ)^(t + 2*d))
    (f : X × Word m → ℝ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, |f x| ≤ R) :
    ∃ (L : Word m →ₗ[𝔽] Word t) (r : Word t → X × Word m), Function.Surjective L ∧
      (∀ j, L (r j).2 = j) ∧
      (∑ x, μ x * f (x,a x)) ≤ avg (fun j => f (r j)) + R / (2:ℝ)^d := by
  have hp := label_source_at hμ ha
  obtain ⟨L,hL,htv⟩ := surplus_project _ hp hd
  obtain ⟨r,hr,he⟩ := surplus_rows μ a hμ L hL f
  exact ⟨L,r,hL,hr,he.trans (surplus_uniform _ _ htv hR (fun j => hf (r j)))⟩

end PolylogExtractors.Lift

end
