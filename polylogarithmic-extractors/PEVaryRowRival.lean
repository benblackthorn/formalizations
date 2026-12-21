module

public import PEThickPrescribe

public section
noncomputable section

/-! # The centered test on the event of valid advice -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Comparison Compression Thick Tower
variable {X Y : Type} {r l n d j h J : ℕ}

@[expose] def valid (j : ℕ) (z : Bundle r n) (w : Word (width r l)) :=
  separate (Thick.labels j z (prefixes (deg j) (fun i => Replace.block i w)))

@[expose] def score (j : ℕ) (C : Word l → Word (deg j + deg j) → Word d)
    (T : Event r d) (z : Bundle r n) (w : Word (width r l)) :=
  contrast T (fun i => reply j C (z i) (Replace.block i w))

theorem restore (w : Word (width r l)) :
    Replace.batch (fun i : Marks r => Replace.block i w) = w := by
  funext t
  simp only [Replace.batch, Replace.block, Strip.pack, Strip.unpack, Equiv.apply_symm_apply,
    Prod.mk.eta]

private def centered (T : Event r d) (z : Word d) (w : Fin r → Word d) :=
  ind (T w z) - avg (fun t => ind (T w t))

private theorem bound (T : Event r d) (z : Word d) (w : Fin r → Word d) :
    |centered T z w| ≤ 1 := bounded T (fun i => Option.elim i z w)

private theorem zero_sum (T : Event r d) (w : Fin r → Word d) :
    ∑ z, centered T z w = 0 := by
  have hp : (0:ℝ) < Fintype.card (Word d) := by positivity
  simp only [centered, avg, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hp.ne',sub_self]

variable [Fintype X] [Fintype Y]
    {P Q : X → Y → ℝ} {U : X → Y → Word (width r l)}
    {C : Word l → Word (deg j+deg j) → Word d}

/-- Evaluation at the numerical prefix is a sum of the two local answers. -/
theorem compare_valid (hc : Comparison.Controls r l (deg j) d h J C)
    (S : X → Finset (Word (width r l)))
    (hq : ∀ x y, |Q x y| ≤ P x y) (hp : (∑ x, ∑ y, P x y) ≤ 1)
    (e₁ : Excludes S h P U) (e₂ : Excludes S h Q U)
    (hg : ∀ x y, 0 < P x y → Gap r l J (S x))
    (a : X → Bundle r n) (b : Y → Bundle r n) (T : Y → Event r d) :
    |∑ x, ∑ y, if valid j (a x+b y) (U x y)
      then Q x y * score j C (T y) (a x+b y) (U x y) else 0| ≤
      (∑ x, ∑ y, P x y)/(2:ℝ)^(100*deg j) + 1/(2:ℝ)^((h:ℝ)/3) := by
  let W := fun x y (i : Marks r) => Replace.block i (U x y)
  have hw : (fun x y => Replace.batch (W x y)) = U := funext fun x => funext fun y => restore _
  have t := hc X Y P Q W S hq hp (hw.symm ▸ e₁) (hw.symm ▸ e₂) hg
    (fun x i => value j (a x i)) (fun y i => value j (b y i))
    (fun y => centered (T y)) (fun y => bound _) (fun y => zero_sum _)
  simp only [valid, separate, Thick.labels, name, Pi.add_apply, Compression.split, score, reply,
    contrast, W, named, centered, prefixes] at t ⊢
  exact t

end PolylogExtractors.Vary

end

/-! ## Quotients and representatives of binary words -/

section

namespace PolylogExtractors.Thick

/-- Project onto a binary coordinate space with kernel equal to the image of the embedding. -/
theorem quotient {m b : ℕ} (E : Word b →ₗ[ZMod 2] Word m) (hi : Function.Injective E) :
    ∃ Q : Word m →ₗ[ZMod 2] Word (m - b),
      Function.Surjective Q ∧ ∀ x, Q x = 0 ↔ ∃ y, E y = x := by
  have hdim : Module.finrank (ZMod 2) (Word m ⧸ LinearMap.range E) =
      Module.finrank (ZMod 2) (Word (m - b)) := by
    rw [Submodule.finrank_quotient, LinearMap.finrank_range_of_inj hi]
    simp [Word]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim
  refine ⟨e.toLinearMap.comp (LinearMap.range E).mkQ,
    e.surjective.comp (LinearMap.range E).mkQ_surjective, fun x => ?_⟩
  change e ((LinearMap.range E).mkQ x) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact LinearMap.mem_range

/-- Choose a representative in the finite set for each word in its image. -/
theorem section_on_image {N m : ℕ} (D : Word N →ₗ[ZMod 2] Word m) (S : Finset (Word N)) :
    ∃ f : Word m → Word N, ∀ z ∈ S.image D, f z ∈ S ∧ D (f z) = z := by
  refine ⟨Function.invFunOn D S, fun z hz => ?_⟩
  exact Function.invFunOn_pos (Finset.mem_image.mp hz)

end PolylogExtractors.Thick

end

/-! ## Separating the distinguished block from the low frequencies -/

section

open Classical

namespace PolylogExtractors.Thick

open Finset Compression Tower

variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ : X → ℝ} {ν : Y → ℝ} {r l p n d s t h ℓ j R q a T : ℕ}

theorem prefix_lift (r : ℕ) (hp : p ≤ l) {ξ : Word p} (hne : ξ ≠ 0) :
    ∃ η : Word l, η ≠ 0 ∧
      Flat.transpose (firstBits r l p) ξ = Flat.transpose (original r l) η := by
  let E : Word l →ₗ[ZMod 2] Word p := {
    toFun := window p 0
    map_add' := fun x y => Window.add x y p 0
    map_smul' := by
      intro c x
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) c with rfl|rfl <;>
        simp
      funext u
      simp [window,digit] }
  refine ⟨Flat.transpose E ξ, ?_, ?_⟩
  · intro h
    apply hne
    have he : Function.Surjective E := Window.onto hp
    have hg : (Flat.linear ξ).comp E = 0 := by
      rw [← Flat.linear_coords ((Flat.linear ξ).comp E)]
      change Flat.linear (Flat.transpose E ξ) = _
      rw [h]
      exact LinearMap.ext fun z => by simp [Flat.eval_linear]
    have hz : Flat.linear ξ = 0 := by
      apply LinearMap.ext
      intro z
      obtain ⟨v, rfl⟩ := he z
      exact DFunLike.congr_fun hg v
    rw [← Flat.coords_linear ξ, hz]
    rfl
  · change Flat.transpose (E.comp (original r l)) ξ = _
    rw [transpose_comp, LinearMap.comp_apply]

end PolylogExtractors.Thick

end

/-! ## Walsh inversion and restriction to a fiber of a linear map -/

section

open Classical

namespace PolylogExtractors.Thick

open Finset

variable {n m : ℕ}

/-- Normalized Walsh coefficients of a bounded weight are bounded by one. -/
theorem hat_abs {f : Word n → ℝ} (hf : Weight f) : Weight (hat f) := by
  intro ξ
  unfold hat
  refine (Avg.abs_le _).trans (Avg.le fun z => ?_)
  rw [abs_mul, Fourier.abs_phase, mul_one]
  exact hf z

/-- Orthogonality recovers each value from the normalized coefficients. -/
theorem inversion (f : Word n → ℝ) (u : Word n) :
    f u = ∑ ξ, hat f ξ * phase ξ u := by
  have hn : (Fintype.card (Word n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [hat, avg, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [eq_div_iff hn, sum_comm]
  simp_rw [mul_assoc, ← mul_sum, Fourier.orth]
  simp [mul_ite]

/-- Averaging translates with the character of `c` selects the frequencies above `c`. -/
theorem twist (D : Word n →ₗ[ZMod 2] Word m) (f : Word n → ℝ) (u : Word n) (c : Word m) :
    (∑ ξ : Word n, if D ξ = c then hat f ξ * phase ξ u else 0) =
      avg (fun w => phase c w * f (u + Flat.transpose D w)) := by
  have hm : (Fintype.card (Word m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [inversion f, mul_sum]
  rw [Avg.sum]
  refine sum_congr rfl fun ξ _ => ?_
  have term (w : Word m) :
      phase c w * (hat f ξ * phase ξ (u + Flat.transpose D w)) =
        hat f ξ * phase ξ u * (phase w (D ξ) * phase w c) := by
    rw [Fourier.sum_input, Fourier.swap ξ (Flat.transpose D w), ← Flat.transpose_eval,
      Fourier.swap c w]
    ac_rfl
  simp_rw [term]
  rw [Avg.cmul, avg, Fourier.orth, mul_div_cancel_left₀ _ hm]
  split <;> simp

end PolylogExtractors.Thick

end

/-! ## The contribution with all advice values prescribed -/

section

open Classical

namespace PolylogExtractors.Thick

open Finset Compression Tower

variable {X Y : Type}
  {μ : X → ℝ} {ν : Y → ℝ} {r l p n d s t h ℓ j R q a T : ℕ}

theorem ind_weight (P : X → Prop) : Weight (fun x => ind (P x)) :=
  fun x => (abs_of_nonneg (Compression.unit (P x)).1).le.trans (Compression.unit (P x)).2

variable [Fintype X] [Fintype Y]

/-- Sum a bound indexed by choices without changing the original input laws. -/
theorem prescribe_sum {I : Type} [Fintype I] {ε : ℝ}
    {f : X → Y → I → ℝ} (h : ∀ i, (∑ x, ∑ y, f x y i) ≤ ε) :
    (∑ x, ∑ y, ∑ i, f x y i) ≤ (Fintype.card I:ℝ) * ε := by
  rw [sum_comm_cycle]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => h i)

variable {U : X → Y → Word (width r l)} {A M : X → Y → ℝ} {ω : X → ℝ}
  {C : Word l → Word (deg j + deg j) → Word d} {L : ℕ}

end PolylogExtractors.Thick

end

/-! ## Replacing a prescribed honest prefix by its uniform mass -/

section

open Classical

namespace PolylogExtractors.Thick

open Finset

variable {n p : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

private theorem prefix_expansion (E : Word n →ₗ[ZMod 2] Word p) (z : Word n) (t : Word p) :
    ((if E z = t then 1 else 0) - 1 / (2:ℝ)^p) =
      avg fun ξ => phase (Flat.transpose E ξ) z * phase ξ t - if ξ = 0 then 1 else 0 := by
  rw [Avg.sub]
  congr 1
  · refine (inversion (fun w => if w = t then 1 else 0) (E z)).trans ?_
    have hh (ξ : Word p) : hat (fun w => if w = t then 1 else 0) ξ =
        phase ξ t / (Fintype.card (Word p) : ℝ) := by
      simp [hat, avg, ite_mul]
    simp only [hh, avg, div_mul_eq_mul_div, ← sum_div, Flat.transpose_eval]
    simp [mul_comm]
  · simp [avg]

/-- Subtracting the uniform mass cancels the zero frequency before the weighted sum. -/
theorem Fresh.replace {μ : X → ℝ} {ν : Y → ℝ} {U : X → Y → Word n}
    {A : X → Y → ℝ} {E : Word n →ₗ[ZMod 2] Word p} {ε : ℝ}
    (h : Fresh μ ν U A E ε) (hε : 0 ≤ ε) (t : Word p)
    (u : X → ℝ) (v : Y → ℝ) (hu : Weight u) (hv : Weight v) :
    |∑ x, ∑ y, μ x * ν y * u x * v y * A x y *
      ((if E (U x y) = t then 1 else 0) - 1 / (2:ℝ)^p)| ≤ ε := by
  simp_rw [prefix_expansion, ← Avg.cmul, ← Avg.sum]
  refine (Avg.abs_le _).trans (Avg.le fun ξ => ?_)
  by_cases hξ : ξ = 0
  · simp [hξ, phase, sign, hε]
  simp only [ite_eq_right hξ, sub_zero, ← mul_assoc, ← sum_mul]
  rw [abs_mul, Fourier.abs_phase, mul_one]
  exact h ξ hξ u v hu hv

end PolylogExtractors.Thick

end

/-! ## Coincidences at the distinguished prefix -/

section

open Classical

namespace PolylogExtractors.Thick

open Finset Compression Tower

variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ : X → ℝ} {ν : Y → ℝ} {r l p n d s t h ℓ j R q a T : ℕ}

variable {U : X → Y → Word n} {A : X → Y → ℝ} {ε : ℝ}
  {E : Word n →ₗ[ZMod 2] Word p}

private theorem split_test (a b : Word p) :
    (∑ c, ind (a = c) * ind (b = c)) = ind (a = b) := by
  simp [ind]

/-- A test of equality of two prescribed evaluations costs at most
one prefix estimate per possible value of the first evaluation. -/
private theorem per_value (h : Fresh μ ν U A E ε) (he : 0 ≤ ε) (t : Word p)
    (f : X → Word p) (g : Y → Word p) :
    (∑ x, ∑ y, μ x*ν y*A x y*ind (f x = g y)*(ind (E (U x y) = t) - 1/(2:ℝ)^p)) ≤
      2^p*ε := by
  simp_rw [← split_test (f _) (g _), mul_sum, sum_mul]
  refine le_trans (prescribe_sum (ε := ε) (fun c => ?_)) (by rw [TV.card_real])
  refine le_trans ?_ ((le_abs_self _).trans (h.replace he t _ _
    (ind_weight (fun x => f x = c)) (ind_weight (fun y => g y = c))))
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => le_of_eq ?_
  by_cases hc : E (U x y) = t <;> simp only [ind, hc, ↓reduceIte] <;> ac_rfl

private theorem unfreeze (h : Fresh μ ν U A E ε) (he : 0 ≤ ε)
    (f : X → Word p → Word p) (g : Y → Word p → Word p) :
    (∑ x, ∑ y, μ x * ν y * A x y *
      (ind (f x (E (U x y)) = g y (E (U x y))) -
        ∑ t, ind (f x t = g y t)*(1/(2:ℝ)^p))) ≤ 2^(2*p)*ε := by
  have hw (x y) : μ x*ν y*A x y *
        (ind (f x (E (U x y)) = g y (E (U x y))) -
        ∑ t, ind (f x t = g y t)*(1/(2:ℝ)^p)) =
      ∑ t, μ x*ν y*A x y*ind (f x t = g y t) * (ind (E (U x y) = t) - 1/(2:ℝ)^p) := by
    have hc : (∑ t, ind (f x t = g y t) * ind (E (U x y) = t)) =
        ind (f x (E (U x y)) = g y (E (U x y))) := by
      simp [ind,mul_ite]
    simp only [mul_assoc, ← mul_sum]
    simp only [mul_sub, sum_sub_distrib, hc]
  simp_rw [hw]
  have ha := prescribe_sum (fun t => per_value h he t (fun x => f x t) (fun y => g y t))
  simpa only [TV.card_real, two_mul, pow_add, mul_assoc] using ha

/-- Only the actual mass on which the sign test is kept pays the root count. -/
theorem one_collision {b : ℕ}
    (h : Fresh μ ν U A E ε) (he : 0 ≤ ε)
    (hμ : Source μ 0) (hν : Source ν 0) (ha : ∀ x y, 0 ≤ A x y)
    (f : X → Word p → Word p) (g : Y → Word p → Word p)
    (hg : ∀ x y, 0 < A x y → (univ.filter fun t => f x t = g y t).card ≤ b) :
    (∑ x, ∑ y, μ x*ν y*A x y*ind (f x (E (U x y)) = g y (E (U x y)))) ≤
      (∑ x, ∑ y, μ x*ν y*A x y*(b/(2:ℝ)^p)) + 2^(2*p)*ε := by
  have z := unfreeze h he f g
  simp only [mul_sub, sum_sub_distrib] at z
  apply (sub_le_iff_le_add'.mp z).trans
  refine add_le_add_left (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_) _
  rcases (ha x y).eq_or_lt with hv | hv
  · simp [← hv]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (hμ.1 x) (hν.1 y)) hv.le)
  have hc : ∑ t, ind (f x t = g y t) ≤ (b:ℝ) := by
    have e : ∑ t, ind (f x t = g y t) =
        ((univ.filter fun t => f x t = g y t).card : ℝ) := by
      rw [← sum_boole]
      refine sum_congr rfl fun t _ => ?_
      by_cases h' : f x t = g y t <;> simp [ind,h']
    rw [e]
    exact_mod_cast hg x y hv
  rw [← sum_mul, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right hc (by positivity)

end PolylogExtractors.Thick

end

/-! ## Root counting on the retained measure -/

section

open Classical
namespace PolylogExtractors.Vary
open Finset Compression Tower Thick

variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ : X → ℝ} {ν : Y → ℝ} {r n j l h : ℕ}
  {U : X → Y → Word (width r l)} {M : X → Y → ℝ}
  {a : X → Bundle r n} {b : Y → Bundle r n}

theorem rival (hμ : Source μ 0) (hν : Source ν 0)
    (ctl : Fresh μ ν U M (firstBits r l (deg j)) (1/(2:ℝ)^h)) (nn : ∀ x y, 0 ≤ M x y)
    (dist : ∀ x y, 0 < M x y → ∀ i, (a x+b y) (some i) ≠ (a x+b y) none)
    (i : Fin r) :
    (∑ x, ∑ y, μ x*ν y*M x y*ind (collide (l := l) j (a x+b y) (U x y) i)) ≤
      (∑ x, ∑ y, μ x*ν y*M x y*(n/(2:ℝ)^deg j)) + 2^(2*deg j)*(1/2^h) := by
  let f := fun (x : X) t => value j (a x (some i)) t - value j (a x none) t
  let g := fun (y : Y) t => value j (b y none) t - value j (b y (some i)) t
  have hx (x y t) :
      (f x t = g y t) = (value j ((a x+b y) (some i)) t = value j ((a x+b y) none) t) := by
    simp only [f,g,Pi.add_apply,Compression.split]
    apply propext
    constructor <;> intro h' <;> linear_combination h'
  have count (x y) (hy : 0 < M x y) :
      (univ.filter fun t => f x t = g y t).card ≤ n := by
    convert Compression.collision (dist x y hy i) j using 2
    ext t
    simp [hx]
  have ce := one_collision ctl (by positivity) hμ hν nn f g count
  simp_rw [hx] at ce
  exact ce

end PolylogExtractors.Vary

end
