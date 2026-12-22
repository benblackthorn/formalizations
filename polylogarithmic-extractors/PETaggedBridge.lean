module

public import PEFlightScalar

public section
noncomputable section

/-! # Address forms for products of marked characters -/

section

namespace PolylogExtractors.Amplify

open Classical Finset Module Six Boxes
local notation "𝔽" => ZMod 2

variable {κ K ι : Type} {e : ℕ}

/-- Two families of site addresses for the paired quadratic forms. -/
abbrev Address (ι : Type) (e : ℕ) := (ι → Word e) × (ι → Word e)

theorem address_card [Fintype ι] [DecidableEq ι] :
    Fintype.card (Address ι e) = 2^(2*(e*Fintype.card ι)) := by
  classical
  simp [Address, Word, ZMod.card, two_mul, pow_add, pow_mul]

theorem weight_cap {H : Type} [Fintype H] {w : H → ℝ} {Q : H → Prop}
    {i j : DecidablePred Q} {z : ℝ} (h : wt w (@filter H Q i univ) ≤ z) :
    wt w (@filter H Q j univ) ≤ z := Mosaic.refilter h

variable [Fintype ι] [DecidableEq ι] [Field K] [Fintype K] [CharP K 2]
  {E : Type} [AddCommGroup E] [Module K E] [Module 𝔽 E] [FiniteDimensional 𝔽 E]
  {X Y : Type} [Fintype X] [Fintype Y]

/-- On every fixed pair of addresses the two diagonal forms account
for the entire joint dependence on the remaining coordinates. -/
@[expose] def AddressForm (J : (ι → E) ≃ₗ[𝔽] Dual 𝔽 (ι → E))
    (c : κ → Word e → K) (ig ib : ι → κ) (h h' : ι → K)
    (a : X → Address ι e) (b : Y → Address ι e)
    (x x' : X → ι → E) (y y' : Y → ι → E) (M : X → Y → ℝ) : Prop :=
  ∀ A D, ∃ u v, Weight u ∧ Weight v ∧ ∀ i j, a i = A → b j = D →
    M i j = u i * v j * sign (crossValue J
      (scales E (edgeScalars c ig h A.1 D.1))
      (scales E (edgeScalars c ib h' A.2 D.2))
      (x i) (x' i) (y j) (y' j) = 0)

end PolylogExtractors.Amplify

end

/-! ## The duality map and sign factorization on a family of tagged sites -/

section

namespace PolylogExtractors.Amplify.Chord

open Classical

local notation "𝔽" => ZMod 2

variable {ι K : Type} [Fintype ι] [Field K] [Algebra 𝔽 K] {l : ℕ}

/-- A vector orthogonal to every test vanishes one site at a time. -/
theorem separates_sites {τ : K →ₗ[𝔽] 𝔽} (hτ : τ ≠ 0) {y : V ι K l}
    (h : ∀ x : V ι K l, (∑ i, τ (polar (x i) (y i))) = 0) : y = 0 := by
  funext i
  refine polar_separates hτ fun z => ?_
  have hz := h (Pi.single i z)
  rw [Finset.sum_eq_single i] at hz
  · rwa [Pi.single_eq_same] at hz
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, polar_zero, map_zero]
  · exact fun hi => (hi (Finset.mem_univ _)).elim

variable [Fintype K] (τ : K →ₗ[𝔽] 𝔽) (hτ : τ ≠ 0)

/-- The second vector selects a functional to be evaluated on the first. -/
@[expose] def J : V ι K l ≃ₗ[𝔽] Module.Dual 𝔽 (V ι K l) :=
  identify (fun y x => ∑ i, τ (polar (x i) (y i)))
    (fun x y => Finset.sum_congr rfl fun i _ => congrArg τ (polar_comm (y i) (x i)))
    (fun y x z => by simp only [Pi.add_apply, polar_add, map_add, Finset.sum_add_distrib])
    (fun _ => separates_sites hτ)

theorem J_scales (m : ι → K) (y x : V ι K l) :
    J τ hτ (scales (E K l) m y) x = ∑ i, τ (m i * polar (x i) (y i)) := by
  change (∑ i, τ (polar (x i) (scales (E K l) m y i))) = _
  simp only [scales_apply, polar_scale]

/-- Pull the two pure products out of the sign. The remaining cross term uses
the same diagonal scalar operator as the rank comparison. -/
theorem product_sign (m : ι → K) (x y : V ι K l) :
    (∏ i, sign (τ (m i * prod (x i + y i)) = 0)) =
      (∏ i, sign (τ (m i * prod (x i)) = 0)) *
      (∏ i, sign (τ (m i * prod (y i)) = 0)) *
      sign (J τ hτ (scales (E K l) m y) x = 0) := by
  rw [J_scales, Mosaic.sign_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prod_add, mul_add, mul_add, map_add, map_add, binary_mul, binary_mul]

end PolylogExtractors.Amplify.Chord

end

/-! ## Factoring the product of local characters at fixed addresses -/

section

namespace PolylogExtractors.Amplify.Chord

open Classical Finset Module Six Boxes
local notation "𝔽" => ZMod 2

variable {κ ι K X Y : Type} {e l : ℕ} [Field K] [Algebra 𝔽 K]

/-- Local quadratic product multiplied by the coefficient for site `i` and address `u`. -/
@[expose] def mark (c : κ → Word e → K) (i : κ) (u : Word e) (z : E K l) : K :=
  c i u * prod z

variable [Fintype ι] (c : κ → Word e → K) (ig ib : ι → κ)
  (β γ : ι → K →ₗ[𝔽] 𝔽) (a : X → Address ι e) (b : Y → Address ι e)
  (x x' : X → V ι K l) (y y' : Y → V ι K l)

/-- Product of binary characters using summed addresses for the coefficients and summed data for
the quadratic terms. -/
@[expose] def block (c : κ → Word e → K) (ig : ι → κ) (β : ι → K →ₗ[𝔽] 𝔽)
    (s t : ι → Word e) (z w : V ι K l) :=
  ∏ i, sign (β i (mark c (ig i) (s i + t i) (z i + w i)) = 0)

theorem block_abs (s t : ι → Word e) (z w : V ι K l) :
    |block c ig β s t z w| = 1 := by
  unfold block
  rw [Finset.abs_prod]
  simp only [binary_abs, prod_const_one]

/-- Product of two block signs, each computed from its own address and data families. -/
@[expose] def pair (r : X) (s : Y) : ℝ :=
  block c ig β (a r).1 (b s).1 (x r) (y s) *
  block c ib γ (a r).2 (b s).2 (x' r) (y' s)

variable [Fintype K] (τ : K →ₗ[𝔽] 𝔽) (hτ : τ ≠ 0)

/-- One input's quadratic sign using site multipliers and the common linear functional `τ`. -/
@[expose] def pureSign (m : ι → K) (z : V ι K l) :=
  ∏ i, sign (τ (m i * prod (z i)) = 0)

omit [Fintype K] in
theorem pure_abs (m : ι → K) (z : V ι K l) : |pureSign τ m z| = 1 := by
  unfold pureSign
  rw [Finset.abs_prod]
  simp only [binary_abs, prod_const_one]

theorem block_factor (h : ι → K) (hh : ∀ i t, β i t = τ (h i * t))
    (s t : ι → Word e) (z w : V ι K l) :
    block c ig β s t z w =
      pureSign τ (edgeScalars c ig h s t) z * pureSign τ (edgeScalars c ig h s t) w *
      sign (J τ hτ (scales (E K l) (edgeScalars c ig h s t) w) z = 0) := by
  unfold pureSign
  rw [← product_sign]
  exact Finset.prod_congr rfl fun i _ => by rw [hh, mark, ← mul_assoc, edgeScalars]

theorem pair_factor (h : ι → K) (hh : ∀ i t, β i t = τ (h i * t))
    (h' : ι → K) (hh' : ∀ i t, γ i t = τ (h' i * t)) :
    AddressForm (J τ hτ) c ig ib h h' a b x x' y y' (pair c ig ib β γ a b x x' y y') := by
  intro A D
  let m := edgeScalars c ig h A.1 D.1
  let d := edgeScalars c ib h' A.2 D.2
  refine ⟨fun r => pureSign τ m (x r) * pureSign τ d (x' r),
          fun s => pureSign τ m (y s) * pureSign τ d (y' s), ?_, ?_, ?_⟩
  · intro r
    simp only [abs_mul, pure_abs, mul_one, le_refl]
  · intro s
    simp only [abs_mul, pure_abs, mul_one, le_refl]
  intro r s hr hs
  unfold pair
  rw [hr, hs, block_factor c ig β τ hτ h hh, block_factor c ib γ τ hτ h' hh',
    crossValue, binary_mul]
  dsimp only [m, d]
  ac_rfl

end PolylogExtractors.Amplify.Chord

end

/-! ## Rewriting the product of all characters as the two selected blocks -/

section

open Classical Finset

namespace PolylogExtractors.Tagged

open Amplify Amplify.Chord
local notation "𝔽" => ZMod 2

variable {e f l h g : ℕ} {K : Type} [Field K] [Algebra 𝔽 K]
  (enc : K ≃ₗ[𝔽] Word f) (c : Fin (2^(e/2)) → Word e → K)

theorem as_pair (G : Fin g ↪ Fin h) (j : Fin g → Option (Fin h))
    (part : ∀ f : Fin h → ℝ, (∏ t, f t) = (∏ i, f (G i)) * (∏ i, (j i).elim 1 f))
    (tag : Fin h → Word (e/2)) (τ : Option (Fin h) → Fin (2^(e/2)))
    (ht : ∀ t, τ (some t) = idx (tag t))
    (β : Fin h → Word f →ₗ[𝔽] 𝔽) (γ : Option (Fin h) → K →ₗ[𝔽] 𝔽)
    (hb : ∀ t, γ (some t) = (β t).comp enc.toLinearMap)
    (x y : TagInput e f l h) :
    (∏ t, if β t (taggedProduct (times enc) (table enc c) (tag t) (x t + y t)) = 0
      then (1 : ℂ) else -1) =
    (↑(pair c (fun i => τ (some (G i))) (fun i => τ (j i))
      (fun i => γ (some (G i))) (fun i => γ (j i))
      (addresses G j) (addresses G j) (first enc G) (remaining enc j)
      (first enc G) (remaining enc j) x y) : ℂ) := by
  let H (t : Fin h) := sign (γ (some t) (mark c (τ (some t)) ((x t).1+(y t).1)
    (data enc (x t).2 + data enc (y t).2)) = 0)
  refine Eq.trans (b := ((∏ t, H t : ℝ) : ℂ)) ?_ ?_
  · rw [Complex.ofReal_prod]
    refine prod_congr rfl fun t _ => ?_
    rw [local_value]
    simp only [H, mark, sign, ht, hb, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    split <;> simp
  rw [part]
  refine congrArg Complex.ofReal ?_
  unfold pair block
  refine congrArg ((∏ i, H (G i)) * ·) (prod_congr rfl fun i _ => ?_)
  dsimp only [addresses, remaining]
  cases j i with
  | none => simp [mark, Chord.prod, sign]
  | some t => rfl

end PolylogExtractors.Tagged

end
