module

public import ADPiece
public import ApproximateDuality
public import ADImage
public import PEName

public section
noncomputable section

/-! # Restricting an input to a finite piece -/

section

open Classical

namespace PolylogExtractors

namespace Boxes

open Finset

variable {X Y : Type} {μ : X → ℝ} {ν : Y → ℝ} {s u : Finset X} {t v : Finset Y}

/-- Unnormalized mass of one side. -/
@[expose] def wt (μ : X → ℝ) (s : Finset X) := ∑ x ∈ s, μ x

theorem nn (h : ∀ x, 0 ≤ μ x) (s : Finset X) : 0 ≤ wt μ s :=
  sum_nonneg fun x _ => h x

theorem up (h : ∀ x, 0 ≤ μ x) (hs : u ⊆ s) : wt μ u ≤ wt μ s :=
  sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => h x)

theorem split_wt (μ : X → ℝ) (hs : u ⊆ s) :
    wt μ u + wt μ (s \ u) = wt μ s := by
  rw [add_comm]
  exact sum_sdiff hs

theorem side_product (μ : X → ℝ) (ν : Y → ℝ) (s : Finset X) (t : Finset Y) :
    boxMass μ ν (s,t) = wt μ s * wt ν t := by
  simp only [boxMass, onBox, wt, sum_mul, mul_sum, mul_one]
  exact sum_comm

/-- Conditional density, extended by zero off the finite piece. -/
@[expose] def cond (μ : X → ℝ) (s : Finset X) (x : X) :=
  if x ∈ s then μ x / wt μ s else 0

theorem restrict_sum [Fintype X] (μ : X → ℝ) (s : Finset X) (f : X → ℝ) :
    (∑ x, cond μ s x * f x) = (∑ x ∈ s, μ x * f x) / wt μ s := by
  simp [cond, ite_mul, div_mul_eq_mul_div, sum_div]

theorem restrict_test [Fintype X] (μ : X → ℝ) (s : Finset X)
    (P : X → Prop) [DecidablePred P] :
    (∑ x, if P x then cond μ s x else 0) =
      wt μ (s.filter P) / wt μ s := by
  have e := restrict_sum μ s (fun x => if P x then 1 else 0)
  simpa only [wt, sum_filter, mul_ite, mul_one, mul_zero] using e

theorem is_source [Fintype X] (h : ∀ x, 0 ≤ μ x) (hs : 0 < wt μ s) :
    Source (cond μ s) 0 := by
  have hn (x : X) : 0 ≤ cond μ s x := by
    unfold cond
    split
    · exact div_nonneg (h x) hs.le
    · exact le_rfl
  have eq : ∑ x, cond μ s x = 1 := by
    simpa using (restrict_sum μ s (fun _ => 1)).trans (by simpa [wt] using div_self hs.ne')
  refine ⟨hn, eq, fun x => ?_⟩
  simpa using (single_le_sum (f := cond μ s) (fun i _ => hn i) (mem_univ x)).trans eq.le

/-- A positive piece with its normalized probability law. -/
@[expose] def lawOn [Fintype X] (μ : X → ℝ) (s : Finset X)
    (h : ∀ x, 0 ≤ μ x) (hs : 0 < wt μ s) : ApproximateDuality.Law X :=
  ⟨cond μ s, (is_source h hs).1, (is_source h hs).2.1⟩

theorem restrict_box [Fintype X] [Fintype Y] (μ : X → ℝ) (ν : Y → ℝ)
    (s : Finset X) (t : Finset Y) (f : X → Y → ℝ) :
    (∑ x, ∑ y, cond μ s x * cond ν t y * f x y) =
      onBox μ ν (s,t) f / (wt μ s * wt ν t) := by
  simp [onBox, cond, ite_mul, mul_ite]
  simp_rw [div_mul_div_comm, div_mul_eq_mul_div, sum_div]

theorem real_cap (μ : X → ℝ) (s : Finset X) (f : X → ℝ)
    (h : ∀ x, 0 ≤ μ x) (hf : ∀ x ∈ s, |f x| ≤ 1) :
    |∑ x ∈ s, μ x * f x| ≤ wt μ s := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun x hx => ?_
  rw [abs_mul, abs_of_nonneg (h x)]
  exact mul_le_of_le_one_right (h x) (hf x hx)

end Boxes
end PolylogExtractors

end

/-! ## Coordinates and their dual projections -/

section

open Classical

namespace PolylogExtractors

namespace Flat

open Finset

variable {n m t : ℕ}

theorem eval_linear (w x : Word n) : linear w x = ∑ i, x i * w i := rfl

@[simp] theorem linear_coords (f : Module.Dual (ZMod 2) (Word n)) :
    linear (coords f) = f := by
  apply LinearMap.ext
  intro x
  have h : (∑ i, x i • (Pi.single i 1 : Word n)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = f (∑ i, x i • (Pi.single i 1 : Word n)) := by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      rfl
    _ = _ := congrArg f h

@[simp] theorem coords_linear (w : Word n) : coords (linear w) = w := by
  ext i
  change linear w (Pi.single i 1) = w i
  rw [eval_linear]
  simp [Pi.single_apply]

theorem transpose_surjective {E : Word m →ₗ[ZMod 2] Word n}
    (h : Function.Injective E) : Function.Surjective (transpose E) := by
  intro w
  obtain ⟨f,hf⟩ := LinearMap.dualMap_surjective_of_injective h (linear w)
  refine ⟨coords f, ?_⟩
  change coords ((linear (coords f)).comp E) = w
  rw [linear_coords]
  change coords (E.dualMap f) = w
  rw [hf, coords_linear]

/-- Evaluation against a vector in the image is unchanged by dual projection. -/
theorem transpose_eval (E : Word m →ₗ[ZMod 2] Word n) (w : Word n) (z : Word m) :
    phase w (E z) = phase (transpose E w) z := by
  rw [Fourier.swap, Fourier.swap (transpose E w)]
  change sign (linear w (E z) = 0) = sign (linear (coords ((linear w).comp E)) z = 0)
  rw [linear_coords]
  rfl

/-- Identify an additive subgroup of the cube with its own binary coordinate space. -/
theorem basis (H : AddSubgroup (Word n)) :
    ∃ m ≤ n, Nonempty (H ≃+ Word m) := by
  let V := AddSubgroup.toZModSubmodule 2 H
  refine ⟨Module.finrank (ZMod 2) V, ?_, ?_⟩
  · simpa [Word, Module.finrank_pi] using V.finrank_le
  · exact ⟨(Module.finBasis (ZMod 2) V).equivFun.toAddEquiv⟩

end Flat

end PolylogExtractors

end

/-! ## The coset condition under a surjective projection -/

section

open Classical

namespace PolylogExtractors

namespace Boxes

open Finset

variable {X Y : Type} {μ : X → ℝ} {ν : Y → ℝ} {s u : Finset X} {t v : Finset Y}

open ApproximateDuality

variable [Fintype X] {n k N : ℕ} {α : ℝ}

/-- The index form of the slope bound is intrinsic to the binary group. -/
theorem spread_iff (p : Law X) (a : X → Word n) (α : ℝ) :
    Spread p.mass a α ↔ hasSlope (imageLaw p a) α := by
  have hindex (H : AddSubgroup (Word n)) :
      (Nat.card H : ℝ) / (2:ℝ)^n = (H.index : ℝ)⁻¹ := by
    have hmul : (H.index:ℝ) * Nat.card H = 2^n := by
      exact_mod_cast H.index_mul_card.trans (by simp [Word])
    have hp : (0:ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
    have hi : (0:ℝ) < H.index := by exact_mod_cast H.index_pos
    rw [← hmul]
    field_simp
  unfold Spread hasSlope
  simp_rw [hindex, Real.inv_rpow (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _),
    cosetMass_imageLaw]

theorem project {p : Law X} {a : X → Word n} (ha : Spread p.mass a α)
    (f : Word n →ₗ[ZMod 2] Word k) (hf : Function.Surjective f) :
    Spread p.mass (fun x => f (a x)) α := by
  rw [spread_iff]
  have h := slope_image ((spread_iff p a _).mp ha) f.toAddMonoidHom hf
  intro B w
  refine le_trans (le_of_eq ?_) (h B w)
  rw [cosetMass_imageLaw, cosetMass_imageLaw]
  have eq := sum_image_mul a p.mass (fun z => if f z - w ∈ B then (1:ℝ) else 0)
  simp only [mul_ite, mul_zero, mul_one] at eq
  exact eq.symm

/-- A piece supplied by the index maximization has relative mass at
    least the full-size normalization, even in a smaller dimension. -/
theorem index_loss (H : AddSubgroup (Word n)) (h : n ≤ N) (ha : 0 < α) :
    (2:ℝ)^(-(α * N)) ≤ (H.index:ℝ)^(-α) := by
  have hm : H.index * Nat.card H = 2^n := H.index_mul_card.trans (by simp [Word])
  have hi : (H.index:ℝ) ≤ (2:ℝ)^N := by
    have hh : H.index ≤ 2^n := by
      rw [← hm]
      exact Nat.le_mul_of_pos_right _ Nat.card_pos
    exact_mod_cast hh.trans (Nat.pow_le_pow_right (by decide) h)
  rw [show -(α*N) = (N:ℝ) * (-α) by ring, Real.rpow_natCast_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast H.index_pos) hi (by linarith)

end Boxes
end PolylogExtractors

end

/-! ## Extracting a spread piece without changing the underlying input -/

section

open Classical

namespace PolylogExtractors

namespace Boxes

open Finset

variable {X Y : Type} {μ : X → ℝ} {ν : Y → ℝ} {s u : Finset X} {t v : Finset Y}

open ApproximateDuality

variable [Fintype X] {n k N : ℕ} {α : ℝ}

private theorem transport (p q : Law X) (a : X → Word n)
    (H : AddSubgroup (Word n)) (b : Word n)
    (hp : 0 < cosetMass (imageLaw p a) H b)
    (e : H ≃+ Word k) (f : X → Word k)
    (hf : ∀ x, a x - b ∈ H → a x = b + (e.symm (f x)).val)
    (hq : ∀ x, q.mass x =
      if a x - b ∈ H then p.mass x / cosetMass (imageLaw p a) H b else 0)
    (he : hasSlope (pieceLaw (imageLaw p a) H b hp) α) :
    Spread q.mass f α := by
  rw [spread_iff]
  have h := slope_image he e.toAddMonoidHom e.surjective
  intro B w
  refine le_trans (le_of_eq ?_) (h B w)
  unfold cosetMass
  refine sum_congr rfl fun z _ => ?_
  suffices hm : (imageLaw q f).mass z =
      (imageLaw (pieceLaw (imageLaw p a) H b hp) e.toAddMonoidHom).mass z by rw [hm]
  rw [imageLaw_mass, imageLaw_mass, sum_eq_single (e.symm z)]
  · simp only [AddEquiv.coe_toAddMonoidHom, e.apply_symm_apply, ↓reduceIte,
      pieceLaw, imageLaw_mass, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [hq x]
    by_cases hx : a x - b ∈ H
    · have e₀ : a x = b + (e.symm z).val ↔ f x = z := by
        rw [hf x hx, add_right_inj, Subtype.val_inj, e.symm.injective.eq_iff]
      simp [e₀, hx, ite_div]
    · have e₀ : a x ≠ b + (e.symm z).val := fun ex => hx (by
        rw [ex, add_sub_cancel_left]
        exact (e.symm z).property)
      simp [hx, e₀]
  · intro u _ hu
    exact ite_eq_right (fun heq => hu (e.eq_symm_apply.mpr heq))
  · simp

/-- Conditional spread in the actual dimension of the selected coset.
    The whole piece consists of points in the same translate. -/
theorem piece (a : X → Word n) (hn : n ≤ N) (ha : 0 < α)
    (hμ : ∀ x, 0 ≤ μ x) (hs : 0 < wt μ s) :
    ∃ u ⊆ s, (2:ℝ)^(-(α*N)) * wt μ s ≤ wt μ u ∧
      ∃ (k : ℕ) (_ : k ≤ n) (E : Word k →ₗ[ZMod 2] Word n) (_ : Function.Injective E)
        (b : Word n) (f : X → Word k),
        (∀ x ∈ u, a x = b + E (f x)) ∧ Spread (cond μ u) f α := by
  let p := lawOn μ s hμ hs
  obtain ⟨H, b, hp, hmass, hspread⟩ := exists_slope_piece (imageLaw p a) α
  let u := s.filter fun x => a x - b ∈ H
  have eh : cosetMass (imageLaw p a) H b = wt μ u / wt μ s := by
    rw [cosetMass_imageLaw]
    exact restrict_test μ s (fun x => a x - b ∈ H)
  have hl := (le_div_iff₀ hs).mp (((index_loss H hn ha).trans hmass).trans eh.le)
  have hu : 0 < wt μ u := lt_of_lt_of_le (mul_pos (by positivity) hs) hl
  obtain ⟨k,hk,⟨e⟩⟩ := Flat.basis H
  let E := AddMonoidHom.toZModLinearMap 2 (H.subtype.comp e.symm.toAddMonoidHom)
  let f := fun x => if hx : a x - b ∈ H then e ⟨a x - b,hx⟩ else 0
  have hf (x : X) (h : a x - b ∈ H) : a x = b + (e.symm (f x)).val := by
    simp [f, h]
  have hi : Function.Injective E := H.subtype_injective.comp e.symm.injective
  refine ⟨u, filter_subset _ _, hl, k, hk, E, hi, b, f,
    fun x hx => hf x (mem_filter.mp hx).2, ?_⟩
  refine transport p (lawOn μ u hμ hu) a H b hp e f hf ?_ hspread
  intro x
  rw [eh]
  by_cases h : a x - b ∈ H
  · by_cases hxs : x ∈ s
    · simp [p, lawOn, cond, u, h, hxs]
      field_simp
    · simp [p, lawOn, cond, u, h, hxs]
  · simp [lawOn, cond, u, h]

end Boxes
end PolylogExtractors

end

/-! ## Integration over a disjoint family of rectangles -/

section

open Classical

namespace PolylogExtractors

namespace Replace

open Finset Boxes

variable {X Y : Type} {μ : X → ℝ} {ν : Y → ℝ} {s : Finset X} {u : Finset Y}
  {b : Finset X × Finset Y} {t h ℓ k l m j N r : ℕ} {W : X → Y → Word t}

variable {f g : X → Y → ℝ}

theorem integral (μ : X → ℝ) (ν : Y → ℝ) (b : Finset X × Finset Y)
    (f : X → Y → ℝ) :
    onBox μ ν b f = ∑ z ∈ b.1 ×ˢ b.2, μ z.1 * ν z.2 * f z.1 z.2 := by
  rw [sum_product]
  rfl

theorem at_most [Fintype X] (a : Source μ k) (s : Finset X) : wt μ s ≤ 1 :=
  (up a.1 (subset_univ s)).trans_eq a.2.1

end Replace
end PolylogExtractors

end

/-! ## Dimension from original masses in a retained rectangle -/

section

open Classical

namespace PolylogExtractors

namespace Replace

open Finset Boxes

variable {X Y : Type} {μ : X → ℝ} {ν : Y → ℝ} {s : Finset X} {u : Finset Y}
  {b : Finset X × Finset Y} {t h ℓ k l m j N r : ℕ} {W : X → Y → Word t}

theorem nonempty {r : ℕ} (a : 1/(2:ℝ)^r ≤ wt μ s) : s.Nonempty := by
  by_contra! e
  rw [e] at a
  simp [wt] at a
  exact (not_le.mpr (by positivity)) a

/-- Original masses at all the labels touched by this subsource. -/
@[expose] def Light [Fintype X] (μ : X → ℝ) (s : Finset X) (f : X → Word m) (k : ℕ) :=
  ∀ x ∈ s, marginalLaw μ f (f x) ≤ 1/(2:ℝ)^k

theorem Light.mono [Fintype X] {f : X → Word m} {s' : Finset X}
    (a : Light μ s f k) (h : s' ⊆ s) : Light μ s' f k :=
  fun x hx => a x (h hx)

theorem Light.many [Fintype X] {f : X → Word m} (a : Light μ s f k)
    (p : ∀ x, 0 ≤ μ x) (b : 1/(2:ℝ)^r ≤ wt μ s) (e : r+j ≤ k) :
    2^j ≤ (s.image f).card := by
  have l : wt μ s ≤ (s.image f).card*(1/(2:ℝ)^k) := by
    calc
      _ = ∑ y ∈ s.image f, ∑ x ∈ s, if f x = y then μ x else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun x hx => by simp [mem_image_of_mem f hx]
      _ ≤ ∑ _ ∈ s.image f, 1/(2:ℝ)^k := by
        apply sum_le_sum
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_) ?_
        case refine_2 =>
          refine le_trans (le_of_eq ?_) (a x hx)
          apply sum_congr rfl
          intro z _
          by_cases e : f z = f x <;> simp [e]
        intro w _ _
        split
        · exact p _
        exact le_rfl
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have t := b.trans l
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at t
  have z : (2:ℝ)^(j+r) ≤ (s.image f).card*2^r :=
    (pow_le_pow_right₀ (by norm_num) (by omega : j+r ≤ k)).trans t
  rw [pow_add] at z
  have h := le_of_mul_le_mul_right z (by positivity)
  exact_mod_cast h

end Replace
end PolylogExtractors

end
