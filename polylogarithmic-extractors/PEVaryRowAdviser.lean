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

/-- Every rival's prefix and evaluation pair differs from the distinguished pair. -/
@[expose] def valid (j : ℕ) (z : Bundle r n) (w : Word (width r l)) :=
  separate (Thick.labels j z (prefixes (deg j) (fun i => Replace.block i w)))

/-- Event indicator on the replies minus its average over a fresh distinguished reply. -/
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

/-! ## Lifting a nonzero prefix frequency to the distinguished block -/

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

/-! ## Indicator weights and sums over prescribed choices -/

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

/-! # Summing the root cost without dropping the selector weight -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Comparison Compression Thick Tower
variable {X Y : Type} {r l n d j h J : ℕ}

/-- This cost is charged to the mass of the retained measure. -/
@[expose] def price (r n j : ℕ) : ℝ :=
  r*(n/(2:ℝ)^deg j) + 1/2^(100*deg j)

/-- This cost is paid once for each tuple, independently of its mass. -/
@[expose] def localCost (r j h : ℕ) : ℝ :=
  r*(2:ℝ)^(2*deg j)*(1/2^h) + 1/(2:ℝ)^((h:ℝ)/3)

theorem invalid (z : Bundle r n) (w : Word (width r l)) (bad : ¬valid j z w) :
    1 ≤ ∑ i, ind (collide (l := l) j z w i) := by
  unfold valid separate Thick.labels at bad
  push Not at bad
  obtain ⟨i,e⟩ := bad
  have hc : collide (l := l) j z w i := (Compression.conflict e.symm).symm
  refine le_trans ?_ (single_le_sum (f := fun k => ind (collide (l := l) j z w k))
    (fun _ _ => (Compression.unit _).1) (mem_univ i))
  rw [ind, ite_eq_left hc]

theorem penalty {A M : ℝ} (ha : |A| ≤ M) (C : Word l → Word (deg j+deg j) → Word d)
    (T : Event r d) (z : Bundle r n) (w : Word (width r l)) :
    A * score j C T z w ≤
      (if valid j z w then A * score j C T z w else 0) +
      ∑ i, M * ind (collide (l := l) j z w i) := by
  have nn : 0 ≤ M := (abs_nonneg _).trans ha
  split
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg nn (Compression.unit _).1)
  · rename_i bad
    rw [zero_add, ← mul_sum]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul ha ((Compression.bounded _ _).trans (invalid z w bad)) (abs_nonneg _) nn

variable [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
  {M : X → Y → ℝ} {U : X → Y → Word (width r l)}
  {a : X → Bundle r n} {b : Y → Bundle r n}

theorem collisions (hμ : Source μ 0) (hν : Source ν 0)
    (fresh : Fresh μ ν U M (firstBits r l (deg j)) (1/(2:ℝ)^h)) (nn : ∀ x y, 0 ≤ M x y)
    (dist : ∀ x y, 0 < M x y → ∀ i, (a x+b y) (some i) ≠ (a x+b y) none) :
    (∑ x, ∑ y, ∑ i, μ x * ν y * M x y *
      ind (collide (l := l) j (a x+b y) (U x y) i)) ≤
    (∑ x, ∑ y, μ x*ν y*M x y) * (r*(n/(2:ℝ)^deg j)) +
      r*(2:ℝ)^(2*deg j)*(1/2^h) := by
  refine (prescribe_sum (rival hμ hν fresh nn dist)).trans ?_
  simp only [Fintype.card_fin, mul_add, ← sum_mul]
  exact le_of_eq (by ring)

end PolylogExtractors.Vary

end

/-! ## Discarding rows on which short lists can violate separation -/

section

open Classical Finset
namespace PolylogExtractors.Vary

variable {X : Type} [Fintype X] {μ : X → ℝ} {n m l J g k h : ℕ}

/-- Rows where no list of J exceptional frequencies sums to τ(v) for nonzero v. -/
@[expose] def safe (μ : X → ℝ) (J k : ℕ) (f : Rows X n m) (τ : Word l → Word n) :=
  univ.filter fun x => ∀ ξ : Fin J → Word n, x ∉ fails μ k f τ ξ

theorem discard (hμ : Source μ 0) (f : Rows X n m) (τ : Word l → Word n)
    (cap : ∀ v ≠ 0, ∀ z, marginalLaw μ (fun x => f x (τ v)) z ≤ 1/(2:ℝ)^g)
    (room : J*(n+k)+h ≤ g) :
    (∑ x, if x ∈ safe μ J k f τ then 0 else μ x) ≤ 1/(2:ℝ)^h := by
  let I := Fin J → Word n
  let E := fun ξ : I => fails μ k f τ ξ
  have count : Fintype.card I = 2^(J*n) := by
    simp only [I, Word, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul,
      Nat.mul_comm n J]
  calc
    _ ≤ ∑ x, ∑ ξ : I, if x ∈ E ξ then μ x else 0 := by
      refine sum_le_sum fun x _ => ?_
      have pos (ξ : I) (_ : ξ ∈ univ) : 0 ≤ if x ∈ E ξ then μ x else 0 := by
        split <;> first | exact hμ.1 _ | exact le_rfl
      split
      · exact sum_nonneg pos
      · rename_i hx
        obtain ⟨ξ,hξ⟩ := not_forall.mp fun q => hx (mem_filter.mpr ⟨mem_univ _,q⟩)
        have e : x ∈ E ξ := not_not.mp hξ
        exact (ite_eq_left e).symm.le.trans (single_le_sum pos (mem_univ ξ))
    _ ≤ ∑ _ : I, (2:ℝ)^(J*k) * (1/2^g) := by
      rw [sum_comm]
      exact sum_le_sum fun ξ _ => by
        simpa only [← sum_filter, filter_mem_eq_inter, univ_inter] using fail_bound hμ k f τ cap ξ
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, count, Nat.cast_pow, Nat.cast_ofNat,
        ← mul_assoc, ← pow_add, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity)
          (by positivity), one_mul, ← pow_add, ← Nat.left_distrib]
      exact pow_le_pow_right₀ one_le_two room

end PolylogExtractors.Vary

end

/-! ## Each retained row has a gap at every nonzero distinguished frequency -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Comparison Thick
variable {X : Type} [Fintype X] {μ : X → ℝ} {r l m J k : ℕ}

theorem gap (hμ : Source μ 0) (hk : 1 ≤ k) (f : Rows X (width r l) m)
    {x : X} (hx : x ∈ safe μ J k f (Flat.transpose (original r l))) :
    Gap r l J (exceptions μ k f x) := by
  refine ⟨zero_mem hμ hk f x, ?_⟩
  intro ξ hξ v hv
  by_contra ne
  exact (mem_filter.mp hx).2 ξ (mem_filter.mpr ⟨mem_univ _,hξ,v,ne,hv⟩)

/-- Zero pads a singleton to a list of any positive length. -/
theorem outside {S : Finset (Word (width r l))} (hJ : 1 ≤ J)
    (hs : Gap r l J S) {η : Word l} (ne : η ≠ 0) :
    Flat.transpose (original r l) η ∉ S := by
  intro he
  let j : Fin J := ⟨0,hJ⟩
  apply ne
  apply hs.2 (fun i => if i = j then Flat.transpose (original r l) η else 0)
  · intro i
    split
    · exact he
    exact hs.1
  · simp

end PolylogExtractors.Vary

end

/-! ## Prefix estimates for nonnegative weights on the retained rows -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Comparison Thick
variable {X Y : Type} [Fintype X] [Fintype Y] {r l p J h : ℕ}
  {μ : X → ℝ} {ν : Y → ℝ} {S : X → Finset (Word (width r l))}
  {U : X → Y → Word (width r l)} {M : X → Y → ℝ}

theorem fresh (hJ : 1 ≤ J) (hp : p ≤ l)
    (hg : ∀ x y, M x y ≠ 0 → Gap r l J (S x))
    (hm : Excludes S h (fun x y => μ x * ν y * M x y) U) :
    Fresh μ ν U M (firstBits r l p) (1/(2:ℝ)^h) := by
  intro ξ hξ u v hu hv
  obtain ⟨η,hη,he⟩ := prefix_lift r hp hξ
  rw [he]
  refine le_of_eq_of_le (congrArg abs ?_) (hm (Flat.transpose (original r l) η) _ _ hu hv)
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split
  · rename_i inside
    have e : M x y = 0 := by
      by_contra hn
      exact outside hJ (hg x y hn) hη inside
    rw [e,mul_zero,zero_mul]
  simp only [mul_assoc,mul_left_comm,mul_comm]

end PolylogExtractors.Vary

end

/-! ## Combining the valid-advice test and all prefix collisions -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Comparison Compression Thick Tower
variable {X Y : Type} [Fintype X] [Fintype Y]
  {r l n d j h J : ℕ} {μ : X → ℝ} {ν : Y → ℝ}
  {M A : X → Y → ℝ} {U : X → Y → Word (width r l)}
  {a : X → Bundle r n} {b : Y → Bundle r n}
  {C : Word l → Word (deg j+deg j) → Word d}

theorem compare (hμ : Source μ 0) (hν : Source ν 0)
    (hc : Comparison.Controls r l (deg j) d h J C) (hJ : 1 ≤ J) (hp : deg j ≤ l)
    (S : X → Finset (Word (width r l)))
    (hA : ∀ x y, |A x y| ≤ M x y) (hM : ∀ x y, M x y ≤ 1)
    (e₁ : Excludes S h (fun x y => μ x * ν y * M x y) U)
    (e₂ : Excludes S h (fun x y => μ x * ν y * A x y) U)
    (hg : ∀ x y, M x y ≠ 0 → Gap r l J (S x))
    (dist : ∀ x y, 0 < M x y → ∀ i, (a x+b y) (some i) ≠ (a x+b y) none)
    (T : Y → Event r d) :
    (∑ x, ∑ y, μ x*ν y*A x y * score j C (T y) (a x+b y) (U x y)) ≤
      (∑ x, ∑ y, μ x*ν y*M x y) * price r n j + localCost r j h := by
  have nn (x y) : 0 ≤ M x y := (abs_nonneg _).trans (hA x y)
  have dom (x y) : |μ x*ν y*A x y| ≤ μ x*ν y*M x y := by
    have pos := mul_nonneg (hμ.1 x) (hν.1 y)
    rw [abs_mul, abs_of_nonneg pos]
    exact mul_le_mul_of_nonneg_left (hA x y) pos
  have top : (∑ x, ∑ y, μ x*ν y*M x y) ≤ 1 := by
    refine (sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_of_le_one_right (mul_nonneg (hμ.1 x) (hν.1 y)) (hM x y)).trans_eq ?_
    rw [← sum_mul_sum, hμ.2.1, hν.2.1, one_mul]
  have hg' (x y) (h : 0 < μ x * ν y * M x y) : Gap r l J (S x) := by
    apply hg x y
    intro hz
    simp [hz] at h
  have validFee := compare_valid hc S dom top e₁ e₂ hg' a b T
  have invalidFee := collisions hμ hν (fresh hJ hp hg e₁) nn dist
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    penalty (dom x y) C (T y) (a x+b y) (U x y)).trans ?_
  simp only [sum_add_distrib]
  refine (add_le_add ((le_abs_self _).trans validFee) invalidFee).trans_eq ?_
  unfold price localCost
  ring

end PolylogExtractors.Vary

end

/-! ## A cover depending only on the first input -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Comparison Lift Thick

variable {X Y : Type} [Fintype X] [Fintype Y] {r l s m J g h T L K e : ℕ}
  {μ : X → ℝ} {ν : Y → ℝ} {a : X → Word s} {b : Y → Word m}
  {U : X → Y → Word (width r l)} {B : Forms (width r l) s m}

/-- Keep the original normalization after discarding rows. -/
@[expose] def trim (E : Finset X) (M : X → Y → ℝ) (x : X) (y : Y) :=
  if x ∈ E then M x y else 0

/-- The atom hypothesis is required only on distinguished frequencies. -/
@[expose] def RowGap (μ : X → ℝ) (a : X → Word s)
    (B : Forms (width r l) s m) (g : ℕ) :=
  ∀ v ≠ 0, ∀ z, marginalLaw μ
    (fun x => row a B x (Flat.transpose (original r l) v)) z ≤ 1/(2:ℝ)^g

theorem cover (room : Room (width r l) m J g h T L K e)
    (hμ : Source μ 0) (hν : Source ν 0) (hb : Spread ν b (1/(20*(T:ℝ))))
    (hu : Chart μ ν a b U B) (cap : RowGap (r := r) (l := l) μ a B g) :
    ∃ (E : Finset X) (S : X → Finset (Word (width r l))),
      (∑ x, if x ∈ E then 0 else μ x) ≤ 1/(2:ℝ)^h ∧
      (∀ x ∈ E, Gap r l J (S x)) ∧
      ∀ M : X → Y → ℝ, Profile M h L →
        Excludes S h (fun x y => μ x * ν y * trim E M x y) U := by
  let E := safe μ J (h+K) (row a B) (Flat.transpose (original r l))
  refine ⟨E,exceptions μ (h+K) (row a B),discard hμ _ _ cap room.lists,
    fun x hx => gap hμ (room.precision.trans (Nat.le_add_right _ _)) _ hx,?_⟩
  intro M hm
  apply excludes room hμ hν hb hu
  have pos : Weight (fun x => if x ∈ E then 1 else 0) := by
    intro x
    by_cases hx : x ∈ E <;> simp [hx]
  have oneY : Weight (fun _ : Y => 1) := by intro y; simp
  unfold trim
  simpa only [mul_one, ite_mul, one_mul, zero_mul] using hm.weights pos oneY

end PolylogExtractors.Vary

end

/-! ## Charging removed rows before summing over the selector tuples -/

section

open Classical Finset
namespace PolylogExtractors.Vary

variable {X Y : Type} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
  {A M f : X → Y → ℝ} {E : Finset X} {p c δ : ℝ}

theorem restore_score (hμ : Source μ 0) (hν : Source ν 0)
    (hA : ∀ x y, |A x y| ≤ M x y) (hM : ∀ x y, M x y ≤ 1) (hp : 0 ≤ p)
    (hf : ∀ x y, |f x y| ≤ 1)
    (lost : (∑ x, if x ∈ E then 0 else μ x) ≤ δ)
    (bound : (∑ x, ∑ y, μ x*ν y*trim E A x y*f x y) ≤
      (∑ x, ∑ y, μ x*ν y*trim E M x y)*p + c) :
    (∑ x, ∑ y, μ x*ν y*(A x y*f x y - M x y*p)) ≤ c + δ := by
  have cut (x y) : A x y*f x y - M x y*p ≤
      (trim E A x y*f x y - trim E M x y*p) + (if x ∈ E then 0 else 1) := by
    by_cases hx : x ∈ E
    · simp [trim,hx]
    simp only [trim,hx,↓reduceIte,zero_mul,sub_zero,zero_add]
    have nn := mul_nonneg ((abs_nonneg _).trans (hA x y)) hp
    apply (sub_le_self _ nn).trans
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf x y)).trans ((hA x y).trans (hM x y))
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (cut x y) (mul_nonneg (hμ.1 x) (hν.1 y))).trans ?_
  simp only [mul_add,sum_add_distrib]
  refine add_le_add ?_ (le_trans (le_of_eq ?_) lost)
  · simp only [mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul]
    exact sub_le_iff_le_add'.mpr bound
  · refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, ← mul_sum, hν.2.1, mul_one]
    split <;> simp

end PolylogExtractors.Vary

end

/-! ## Common comparison on one pair of pieces, for both seed constructions -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Compression Thick Tower Lift

variable {X Y : Type} [Fintype X] [Fintype Y]
  {r l n d j h J s m g T L K e : ℕ}
  {μ : X → ℝ} {ν : Y → ℝ} {ω : X → ℝ}
  {u : X → Word s} {v : Y → Word m} {B : Forms (width r l) s m}
  {M A : X → Y → ℝ} {U : X → Y → Word (width r l)}
  {a : X → Bundle r n} {b : Y → Bundle r n}
  {C : Word l → Word (deg j+deg j) → Word d}

theorem piece (room : Room (width r l) m J g h T L K e)
    (hμ : Source μ 0) (hν : Source ν 0) (hv : Spread ν v (1/(20*(T:ℝ))))
    (hu : Chart μ ν u v U B) (cap : RowGap (r := r) (l := l) μ u B g)
    (hc : Comparison.Controls r l (deg j) d h J C) (hJ : 1 ≤ J) (hp : deg j ≤ l)
    (hA : Profile A h L) (hM : Profile M h L) (hw : Weight ω)
    (dom : ∀ x y, |A x y| ≤ M x y)
    (dist : ∀ x y, 0 < M x y → ∀ i, (a x+b y) (some i) ≠ (a x+b y) none)
    (D : Y → Event r d) :
    (∑ x, ∑ y, μ x*ν y*(ω x*A x y * score j C (D y) (a x+b y) (U x y) -
      M x y * price r n j)) ≤ localCost r j h + 1/2^h := by
  obtain ⟨E,S,lost,hg,off⟩ := cover room hμ hν hv hu cap
  have weighted : Profile (fun x y => ω x*A x y) h L := by
    simpa only [mul_one] using hA.weights hw (show Weight (fun _ : Y => 1) by intro y; simp)
  have cap₁ (x y) : |ω x*A x y| ≤ M x y := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw x)).trans (dom x y)
  have cap₂ (x y) : M x y ≤ 1 := (le_abs_self _).trans (hM.1 x y)
  refine restore_score (f := fun x y => score j C (D y) (a x+b y) (U x y))
    (A := fun x y => ω x*A x y) hμ hν cap₁ cap₂ (by unfold price; positivity)
    (fun _ _ => bounded _ _) lost ?_
  refine compare hμ hν hc hJ hp S ?_ ?_ (off M hM) (off _ weighted) ?_ ?_ D
  · intro x y
    by_cases hx : x ∈ E
    · simpa only [trim, hx, ↓reduceIte] using cap₁ x y
    simp [trim,hx]
  · intro x y
    by_cases hx : x ∈ E
    · simpa only [trim, hx, ↓reduceIte] using cap₂ x y
    simp [trim,hx]
  · intro x y he
    exact hg x (by by_contra hn; simp [trim,hn] at he)
  · intro x y he
    apply dist x y
    unfold trim at he
    split at he
    · exact he
    exact (lt_irrefl _ he).elim

end PolylogExtractors.Vary

end

/-! # A single good projection is enough, with no hypothesis on the other first-side words -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Thick Tower Compression Lift
local notation "𝔽" => ZMod 2
variable {X Y : Type} [Fintype X] [Fintype Y]
  {r l n d i j h J s t g k T L K e : ℕ}
  {μ : X → ℝ} {ν : Y → ℝ} {ω : X → ℝ}
  {u : X → Word s} {v : Y → Word t}
  {P : Word s →ₗ[𝔽] Word (deg i+deg i)}
  {R : Word t →ₗ[𝔽] Word (width r (deg i+deg i))}
  {c : Word (deg i+deg i)} {z : Word (width r (deg i+deg i))}
  {f : Marks r → X → Word (deg i+deg i)} {w : Marks r → Y → Word (deg i+deg i)}
  {M A : X → Y → ℝ} {a : X → Bundle r n} {b : Y → Bundle r n}
  {C : Word l → Word (deg j+deg j) → Word d}

theorem original_gap (hμ : Source μ 0) (hc : Cosets μ u k g)
    (hf : ∀ x, 0 < μ x → f none x = c + P (u x))
    (rank : ∀ ξ : Word l, ξ ≠ 0 → k ≤ Thick.rank
      (cross i l r (copies r P) R (Flat.transpose (original r l) ξ))) :
    RowGap (r := r) (l := l) μ (packed f) (cross i l r LinearMap.id R) g := by
  intro ξ hξ y
  exact fiber hμ hc _ (rank ξ hξ) _
    (fun x z hx hz => same_label R ξ x z (hf x hx) (hf z hz)) y

theorem projected_piece (room : Room (width r l) t J g h T L K e)
    (hμ : Source μ 0) (hν : Source ν 0) (hu : Cosets μ u k g)
    (hv : Spread ν v (1/(20*(T:ℝ))))
    (hf : ∀ x, 0 < μ x → f none x = c + P (u x))
    (hw : ∀ y, 0 < ν y → packed w y = z + R (v y))
    (rank : ∀ ξ : Word l, ξ ≠ 0 → k ≤ Thick.rank
      (cross i l r (copies r P) R (Flat.transpose (original r l) ξ)))
    (hc : Comparison.Controls r l (deg j) d h J C) (hJ : 1 ≤ J) (hp : deg j ≤ l)
    (hA : Profile A h L) (hM : Profile M h L) (hω : Weight ω)
    (dom : ∀ x y, |A x y| ≤ M x y)
    (dist : ∀ x y, 0 < M x y → ∀ i, (a x+b y) (some i) ≠ (a x+b y) none)
    (D : Y → Event r d) :
    (∑ x, ∑ y, μ x*ν y*(ω x*A x y *
      score j C (D y) (a x+b y) (products i l f w x y) - M x y * price r n j)) ≤
    localCost r j h + 1/2^h := by
  have ht (x) (_ : 0 < μ x) : packed f x = 0 + (LinearMap.id (R := 𝔽)) (packed f x) :=
    (zero_add _).symm
  exact piece room hμ hν hv (chart ht hw) (original_gap hμ hu hf rank) hc hJ hp
    hA hM hω dom dist D

end PolylogExtractors.Vary

end

/-! ## The score on a fixed unmarked rectangle -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Thick Tower Compression Lift
local notation "𝔽" => ZMod 2

/-- All numerical requirements of one unmarked selector tuple. -/
structure Shape (i j l r T J h L K e g a b k : ℕ) : Prop where
  room : Room (width r l) (width r (deg i + deg i)) J g h T L K e
  count : r+1 ≤ T
  nonzero : 1 ≤ J
  segment : deg j ≤ l
  output : l ≤ deg i
  left : h+a ≤ b
  right : h+((deg i+deg i)/20+1)+k ≤ b
  cross : deg i+deg i+g ≤ k+a

/-- Comparison error on one unmarked rectangle, including three additional terms of size 2^(−h). -/
@[expose] def pieceCost (r j h : ℕ) : ℝ := localCost r j h + 1/2^h + 1/2^h + 1/2^h

variable {X Y : Type} [Fintype X] [Fintype Y]
  {r l n d i j h J b g k T L K e u N : ℕ}
  {μ : X → ℝ} {ν : Y → ℝ} {ω : X → ℝ}
  {f : Marks r → X → Word (deg i+deg i)} {w : Marks r → Y → Word (deg i+deg i)}
  {M A : X → Y → ℝ} {a : X → Bundle r n} {z : Y → Bundle r n}
  {C : Word l → Word (deg j+deg j) → Word d}

theorem compare_box (shape : Shape i j l r T J h L K e g u b k)
    (p : Source μ N) (q : Source ν N)
    {S : Finset X} {V : Finset Y}
    (hf : Replace.Light μ S (f none) b) (hg : Replace.Light ν V (w none) b)
    (hc : Comparison.Controls r l (deg j) d h J C)
    (hA : Profile A h L) (hM : Profile M h L) (hω : Weight ω)
    (dom : ∀ x y, |A x y| ≤ M x y)
    (dist : ∀ x y, 0 < M x y → ∀ i, (a x+z y) (some i) ≠ (a x+z y) none)
    (D : Y → Event r d) :
    onBox μ ν (S,V) (fun x y => ω x*A x y *
      score j C (D y) (a x+z y) (products i l f w x y) - M x y * price r n j) ≤
    pieceCost r j h := by
  unfold pieceCost
  refine peel_right p q shape.count shape.left shape.right hf hg
    (by unfold localCost; positivity) _ ?_ ?_
  · intro x y
    have nn := (abs_nonneg _).trans (dom x y)
    refine (sub_le_self _ (mul_nonneg nn (by unfold price; positivity))).trans ?_
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (Compression.bounded _ _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (hA.1 x y)).trans (hω x))
  intro P Q hP atoms hQ
  obtain ⟨hq,t,ht,R,y,v,eq,sv,big⟩ := hQ
  have caps := cosets_of_atoms hP atoms shape.cross
  have aff (x) (_ : 0 < P x) : f none x = 0 + (LinearMap.id (R := 𝔽)) (f none x) :=
    (zero_add _).symm
  have room : Room (width r l) t J g h T L K e :=
    {shape.room with ratio := (Nat.mul_le_mul_left 2 ht).trans shape.room.ratio}
  refine projected_piece room hP hq caps sv aff eq ?_ hc shape.nonzero shape.segment
    hA hM hω dom dist D
  intro ξ hξ
  have hb := rank_cross (copies r (LinearMap.id (R := 𝔽))) R hξ shape.output
  rw [copy_original,LinearMap.range_id,finrank_top,
    show Module.finrank 𝔽 (Word (deg i+deg i)) = deg i+deg i by simp [Word]] at hb
  exact big.trans (Nat.le_of_add_le_add_left hb)

end PolylogExtractors.Vary

end

/-! ## A single budget for both choices of directions -/

section

namespace PolylogExtractors.Vary

open Thick Tower

/-- Allowed block lengths, error exponents and list sizes for t comparisons at precision p. -/
structure Bounds (c t p l h J : ℕ) : Prop where
  initial : p ≤ l
  last : l ≤ allowance c t*p
  start : 100*t*p ≤ h
  finish : h ≤ allowance c t*p
  one : 1 ≤ J
  size : J ≤ allowance c t

variable {c u P t D L m k n p r l h J : ℕ}

/-- Positivity and precision requirements with sufficient projection width and source entropy for
comparison. -/
structure Numeric (c u P t D L m k p : ℕ) : Prop where
  quality : 1 ≤ c
  count : 1 ≤ t
  slope : 1 ≤ D
  rank : 1 ≤ L
  precision : 1 ≤ p
  bits : p ≤ u*P
  label : budget c u P t D L ≤ m
  input : budget c u P t D L ≤ k

namespace Numeric

variable (a : Numeric c u P t D L m k p)
include a

theorem room_in : 8192*(allowance c t*p) ≤ k :=
  (margin c a.count a.slope a.rank a.bits).1.trans a.input

theorem room_out : 8192*(allowance c t*p) ≤ m :=
  (margin c a.count a.slope a.rank a.bits).1.trans a.label

theorem size : t ≤ k := by
  have h₁ := Nat.le_mul_of_pos_left t a.quality
  have h₂ := Nat.le_mul_of_pos_right (c*t) (Nat.succ_pos t.sqrt)
  exact (h₁.trans h₂).trans ((Nat.le_mul_of_pos_right _ a.precision).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8192)).trans a.room_in))

theorem lower : t*(allowance c t*p) ≤ threshold c t D m :=
  (margin c a.count a.slope a.rank a.bits).2.trans
    (threshold_high a.quality a.count a.slope a.bits a.label)

theorem small : allowance c t*p ≤ threshold c t D m :=
  (Nat.le_mul_of_pos_left _ a.count).trans a.lower

theorem bits_in : 8192*p ≤ k :=
  (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (allowance_pos a.quality a.count))).trans
    a.room_in

theorem bits_out : 8192*p ≤ m :=
  (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (allowance_pos a.quality a.count))).trans
    a.room_out

theorem make_room (b : Bounds c t p l h J) (hr : r+1 ≤ t) (hn : n ≤ t*D*m) :
    Room (width r l) n J (gapSize c t D m) h (t*D) L (threshold c t D m) (exponent c t D) := by
  let K := threshold c t D m
  have hk : 1 ≤ K := (show 1 ≤ allowance c t*p from
    Nat.mul_pos (allowance_pos a.quality a.count) a.precision).trans a.small
  have hh := b.finish.trans a.small
  have hw : width r l ≤ K := by
    rw [width,Compression.count]
    exact (Nat.mul_le_mul hr b.last).trans a.lower
  refine ⟨?_, le_trans (Nat.mul_pos (Nat.mul_pos (by decide) a.count) a.precision) b.start,
    Nat.mul_pos a.count a.slope,hk,a.rank,exp_fits a.quality a.count a.slope hk hn, ?_⟩
  · have z := Nat.le_mul_of_pos_left K (allowance_pos a.quality a.count)
    have d : width r l+(h+K) ≤ 3*K := by omega
    refine (Nat.add_le_add (Nat.mul_le_mul b.size d) (hh.trans z)).trans_eq ?_
    unfold K gapSize
    ring
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b.finish)))).trans
      (threshold_high a.quality a.count a.slope a.bits a.label)

end Numeric
end PolylogExtractors.Vary

end

/-! ## Using the same comparison program in the two branches -/

section

namespace PolylogExtractors.Vary

open Comparison Tower

/-- Uniform advice algorithm with size bounds and weighted guarantees for every allowed rival
count. -/
structure Adviser where
  /-- Common multiplier bounding block length, error exponent and exceptional list size. -/
  c : ℕ
  pos : 1 ≤ c
  /-- Number of compressed product bits supplied with each name. -/
  l : Cases → ℕ
  /-- Exponent controlling the required Fourier bounds outside the exceptional frequencies. -/
  h : Cases → ℕ
  /-- Number of exceptional frequencies whose sum must avoid nonzero frequencies on the
    distinguished block. -/
  J : Cases → ℕ
  sizes : ∀ i, Bounds c i.val.T i.val.p (l i) (h i) (J i)
  length : Program (fun i : Cases => i.val.T+i.val.p)
    (fun i => registers i.val.args) l
  /-- Map a compressed block and its two-part advice to the d-bit reply. -/
  G : (i : Cases) → Word (l i) → Word (i.val.p+i.val.p) → Word i.val.d
  law : ∀ i, ∀ r : ℕ, r+1 ≤ i.val.T →
    Controls r (l i) i.val.p i.val.d (h i) (J i) (G i)
  run : Program (fun z : (i : Cases) × Word (l i) × Word (i.val.p+i.val.p) =>
    z.1.val.T+z.1.val.p) (fun z => registers (z.1.val.args ++ [number z.2.1,number z.2.2]))
    (fun z => number (G z.1 z.2.1 z.2.2))

theorem adviser (h : WeightedAdvice) : Nonempty Adviser := by
  obtain ⟨c,hc,l,h,J,b,pl,G,test,pg⟩ := h
  refine ⟨c,hc,l,h,J,?_,pl,G,test,pg⟩
  intro i
  obtain ⟨u,v,x,y,z,w⟩ := b i
  exact ⟨u,v,x,y,z,w⟩

namespace Adviser

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} (u : Adviser)
  (w : X → Cases) (hn : Small N F (fun x => (w x).val.n))
  (ht : Small N F (fun x => (w x).val.T)) (hp : Small N F (fun x => (w x).val.p))
  (hd : Small N F (fun x => (w x).val.d))

include hn ht hp hd

theorem small : Small N F (fun x => u.l (w x)) := by
  constructor
  · refine u.length.runComputed w (ht.add hp).b 4 ?_ ?_
    · intro i
      match i with
      | 0 => exact hn.p
      | 1 => exact ht.p
      | 2 => exact hp.p
      | 3 => exact hd.p
      | _+4 => exact .const 0
    · intro x i hi
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
      rfl
  · refine (((Small.const u.c).mul ht).mul (ht.add (.const 1)) |>.mul hp).b.of_le ?_
    intro x
    exact (u.sizes (w x)).last.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.sqrt_le_self _))))

theorem program {a : (x : X) → Word (u.l (w x))}
    {b : (x : X) → Word ((w x).val.p+(w x).val.p)}
    (ha : Program N F (fun x => number (a x))) (hb : Program N F (fun x => number (b x))) :
    Program N F (fun x => number (u.G (w x) (a x) (b x))) := by
  refine u.run.runComputed (fun x => ⟨w x,a x,b x⟩) (ht.add hp).b 6 ?_ ?_
  · intro i
    match i with
    | 0 => exact hn.p
    | 1 => exact ht.p
    | 2 => exact hp.p
    | 3 => exact hd.p
    | 4 => exact ha
    | 5 => exact hb
    | _+6 => exact .const 0
  · intro x i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
    rfl

end Adviser
end PolylogExtractors.Vary

end
