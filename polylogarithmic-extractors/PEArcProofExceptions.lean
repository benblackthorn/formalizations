module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import PEArcOrbitPower

public section
noncomputable section

/-! # Distinct advice under binary Frobenius powers -/

section

namespace PolylogExtractors.Arc

open Orbit

variable {E F : Type*} [Field E] [Field F] [Algebra E F] [CharP F 2]
variable {θ : F} {a z z' : E}
local notation "ι" => algebraMap E F

private theorem binary_residue (m : ℕ) : 2 ^ m % 3 = 1 ∨ 2 ^ m % 3 = 2 := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

/-- A dependence between the four products of the two advice pairs is trivial.
Only the chosen Frobenius power needs the fixed-point hypothesis. -/
theorem advice_coefficients (li : LinearIndependent E (fun i : Fin 9 => θ ^ i.val))
    (hθ : θ ^ 9 = ι a) (ha : a ≠ 0) (m : ℕ)
    (hfix : θ ^ (2 ^ m : ℕ) = θ → ∀ x : F, x ^ (2 ^ m : ℕ) = x) (hz : z ≠ z')
    {A B C J : E} (h : ι A + ι B * advice θ z' + ι C * advice θ z ^ (2 ^ m : ℕ) +
      ι J * advice θ z' * advice θ z ^ (2 ^ m : ℕ) = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ J = 0 := by
  let N : ℕ := 2 ^ m
  let D := Algebra.adjoin E {θ ^ 3}
  let s := (θ ^ 3) ^ (N / 3)
  have hne : θ ≠ 0 := by simpa using li.ne_zero (1 : Fin 9)
  have hs : s ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hne)
  have ht : θ ^ N = s * θ ^ (N % 3) := reduce_cube θ N
  have hd : θ ^ 3 ∈ D := Algebra.self_mem_adjoin_singleton E _
  have hsd : s ∈ D := pow_mem hd _
  let u := cubicPart θ z'
  let v := cubicPart θ z ^ N
  have hu : u ∈ D := cubicPart_mem θ z'
  have hv : v ∈ D := pow_mem (cubicPart_mem θ z) _
  let X := ι A + ι B * u + ι C * v + ι J * u * v
  let Y := ι B + ι J * v
  let W := ι C + ι J * u
  have hm : ∀ b : E, ι b ∈ D := D.algebraMap_mem
  have hx : X ∈ D := add_mem (add_mem (add_mem (hm A) (mul_mem (hm B) hu))
    (mul_mem (hm C) hv)) (mul_mem (mul_mem (hm J) hu) hv)
  have hy : Y ∈ D := add_mem (hm B) (mul_mem (hm J) hv)
  have hw : W ∈ D := add_mem (hm C) (mul_mem (hm J) hu)
  rw [advice_eq, advice_eq, add_pow_char_pow] at h
  have he : X + Y * θ + W * θ ^ N + ι J * θ * θ ^ N = 0 := by
    change ι A + ι B * (θ + u) + ι C * (θ ^ N + v) + ι J * (θ + u) * (θ ^ N + v) = 0 at h
    rw [← h]
    dsimp only [X, Y, W]
    ring1
  rcases binary_residue m with hr | hr
  · rw [hr, pow_one] at ht
    rw [ht] at he
    -- Only the product contributes to the class of degree two.
    obtain ⟨h₀, h₁, h₂⟩ := Orbit.split li hθ hx (add_mem hy (mul_mem hw hsd))
      (mul_mem (hm J) hsd) (by rw [← he]; ring1)
    have hJ : J = 0 := (map_eq_zero ι).mp ((mul_eq_zero.mp h₂).resolve_right hs)
    simp only [X, Y, W, hJ, map_zero, zero_mul, add_zero] at h₀ h₁
    obtain ⟨hA, hB, hC⟩ := residue_one li hfix hz hs ht h₁ h₀
    exact ⟨hA, hB, hC, hJ⟩
  · rw [hr] at ht
    rw [ht] at he
    -- The product now contributes a multiple of the cube to the constant class.
    obtain ⟨h₀, h₁, h₂⟩ := Orbit.split li hθ
      (add_mem hx (mul_mem (mul_mem (hm J) hsd) hd)) hy (mul_mem hw hsd)
      (by rw [← he]; ring1)
    obtain ⟨hB, hJ⟩ := residue_two li hθ ha hr (z := z) (B := B) (J := J) h₁
    have hC : C = 0 := by
      simpa [W, hJ] using (mul_eq_zero.mp h₂).resolve_right hs
    exact ⟨by simpa [X, hB, hC, hJ] using h₀, hB, hC, hJ⟩

end PolylogExtractors.Arc

end

/-! ## Exceptional points in an extension of degree nine -/

section

namespace PolylogExtractors.Arc
open IntermediateField Module Polynomial

variable {E F : Type} [Field E] [Field F] [Algebra E F] [Fintype F]

/-- Degree is constant along a translate of the base field. -/
theorem pole_degree_add (c : F) (t : E) :
    (minpoly E (c + algebraMap E F t)).natDegree = (minpoly E c).natDegree := by
  rw [← adjoin.finrank (IsIntegral.of_finite E _), adjoin_simple_add_algebraMap,
    adjoin.finrank (IsIntegral.of_finite E c)]

private theorem proper_degree_dvd_three {d : ℕ} (hd : d ∣ 9) (hlt : d < 9) : d ∣ 3 := by
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three (m := 2)).mp hd
  have hk' : k ≤ 1 := by
    by_contra h
    have : k = 2 := by omega
    subst k
    exact (lt_irrefl 9) hlt
  exact (pow_dvd_pow 3 hk').trans (by rw [pow_one])

variable [Fintype E]

private theorem pole_pow_of_small_degree (hF : finrank E F = 9) {c : F}
    (hc : (minpoly E c).natDegree < 9) : c ^ (Fintype.card E ^ 3) = c := by
  have hi := IsIntegral.of_finite E c
  have hd := minpoly.degree_dvd hi
  rw [hF] at hd
  obtain ⟨k, hk⟩ := proper_degree_dvd_three hd hc
  let K := E⟮c⟯
  let _ := Fintype.ofFinite K
  let y : K := ⟨c, mem_adjoin_simple_self E c⟩
  have hcard : Fintype.card K = Fintype.card E ^ (minpoly E c).natDegree := by
    rw [Module.card_eq_pow_finrank (K := E), adjoin.finrank hi]
  have hy := FiniteField.pow_card_pow k y
  rw [hcard, ← pow_mul, ← hk] at hy
  exact congrArg (fun z : K => (z : F)) hy

/-- All exceptional parameters, including zero, are roots of the same polynomial. -/
theorem pole_small_degree_card (hF : finrank E F = 9) (s : Finset F)
    (hs : ∀ c ∈ s, (minpoly E c).natDegree < 9) : s.card ≤ Fintype.card E ^ 3 := by
  have hq : 1 < Fintype.card E ^ 3 := Nat.one_lt_pow (by decide) Fintype.one_lt_card
  refine le_trans (card_le_degree_of_subset_roots (p := X ^ (Fintype.card E ^ 3) - X)
    (Z := s) ?_) (natDegree_X_pow_sub_X hq).le
  intro c hc
  rw [mem_roots (X_pow_sub_X_ne_zero hq), IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
  exact pole_pow_of_small_degree hF (hs c hc)

end PolylogExtractors.Arc

end

/-! ## Independence of nine reciprocals -/

section

namespace PolylogExtractors.Arc
open Polynomial

variable {E F : Type} [Field E] [Field F] [Algebra E F]

private theorem pole_vanishing {c : F} (hc : 9 ≤ (minpoly E c).natDegree)
    {p : E[X]} (hd : p.natDegree ≤ 8) (hp : aeval c p = 0) : p = 0 := by
  by_contra hn
  have h := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E c hn hp)
  exact (by decide : ¬ 9 ≤ 8) (hc.trans (h.trans hd))

/-- A linear relation clears to a polynomial of degree at most eight.
Evaluation at each pole recovers the corresponding coefficient. -/
theorem pole_reciprocals_independent {c : F} (hc : 9 ≤ (minpoly E c).natDegree)
    {s : Finset E} (hs : s.card = 9) :
    LinearIndepOn E (fun t : E => (c - algebraMap E F t)⁻¹) (s : Set E) := by
  classical
  have hn (t : E) : c - algebraMap E F t ≠ 0 := by
    intro ht
    apply X_sub_C_ne_zero t
    apply pole_vanishing hc
    · rw [natDegree_X_sub_C]
      decide
    · rw [map_sub, aeval_X, aeval_C, ht]
  refine linearIndepOn_finset_iff.mpr ?_
  intro m hm i hi
  let d := ∏ j ∈ s, (c - algebraMap E F j)
  let f (t : E) := ∏ j ∈ s.erase t, (X - C j)
  have hclear (t : E) (ht : t ∈ s) :
      aeval c (f t) = d * (c - algebraMap E F t)⁻¹ := by
    simp only [f, map_prod, map_sub, aeval_X, aeval_C]
    rw [show d = _ from (s.prod_erase_mul (fun j => c - algebraMap E F j) ht).symm,
      mul_inv_cancel_right₀ (hn t)]
  have hp : ∑ t ∈ s, C (m t) * f t = 0 := by
    apply pole_vanishing hc
    · apply natDegree_sum_le_of_forall_le
      intro t ht
      refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem ht, hs]
      decide
    · rw [map_sum, ← mul_zero d, ← hm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [map_mul, aeval_C, hclear t ht, mul_smul_comm, Algebra.smul_def]
  have he := congrArg (eval i) hp
  simp only [eval_finsetSum, eval_mul, eval_C, f, eval_prod, eval_sub, eval_X, eval_zero] at he
  rw [Finset.sum_eq_single_of_mem i hi] at he
  · exact (mul_eq_zero.mp he).resolve_right (Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (Finset.ne_of_mem_erase hj).symm)
  · intro j _ hji
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, hi⟩) (sub_self i), mul_zero]

end PolylogExtractors.Arc

end

/-! ## Simple-pole matches on a line of degree nine -/

section

namespace PolylogExtractors.Arc
open Module Submodule

variable {E F : Type} [Field E] [Field F] [Algebra E F] [FiniteDimensional E F]

private theorem pole_reciprocals_card {c : F} (hc : 9 ≤ (minpoly E c).natDegree)
    (V : Submodule E F) (hV : finrank E V ≤ 8)
    {s : Finset E} (hs : ∀ t ∈ s, (c - algebraMap E F t)⁻¹ ∈ V) : s.card ≤ 8 := by
  by_contra! h
  obtain ⟨r, hrs, hr⟩ := Finset.exists_subset_card_eq (show 9 ≤ s.card from h)
  let v : r → V := fun t => ⟨(c - algebraMap E F t.val)⁻¹, hs _ (hrs t.property)⟩
  have hv : LinearIndependent E v :=
    LinearIndependent.of_comp V.subtype (pole_reciprocals_independent hc hr).linearIndependent
  have hcard := hv.fintype_card_le_finrank.trans hV
  rw [Fintype.card_coe, hr] at hcard
  exact (by decide : ¬ 9 ≤ 8) hcard

/-- For a fixed nonzero direction, at most eight parameters give matches
when the normalized offset has degree at least nine. -/
theorem pole_line_card (W' : Submodule E F) (hW' : finrank E W' = 7)
    {e A : F} (he : e ≠ 0) (hA : A ≠ 0) (B : F)
    {c : F} (hc : 9 ≤ (minpoly E c).natDegree) {s : Finset E}
    (hs : ∀ t ∈ s, B + A / ((c - algebraMap E F t) * e) ∈ W') : s.card ≤ 8 := by
  let U := W' ⊔ E ∙ B
  have hU : finrank E U ≤ 8 := by
    refine (W'.finrank_add_le_finrank_add_finrank (E ∙ B)).trans ?_
    rw [hW']
    have hB : finrank E (E ∙ B) ≤ 1 := (finrank_span_le_card {B}).trans (by simp)
    exact Nat.add_le_add_left hB 7
  let L := LinearMap.mul E F (e / A)
  refine pole_reciprocals_card hc (U.map L) ((finrank_map_le L U).trans hU) ?_
  intro t ht
  have hB : B ∈ U := mem_sup_right (mem_span_singleton_self B)
  have hm := U.sub_mem (mem_sup_left (hs t ht)) hB
  rw [add_sub_cancel_left] at hm
  refine ⟨_, hm, ?_⟩
  unfold L
  rw [LinearMap.mul_apply', div_mul_div_cancel₀ hA, div_mul_cancel_right₀ he]

end PolylogExtractors.Arc

end

/-! ## Nonaffine simple-pole bound in degree nine -/

section

namespace PolylogExtractors.Arc
open Classical Finset Module

variable {E : Type} [Field E] [Fintype E]

/-- Sum over all origins of lines. Each point occurs once for each scalar. -/
private theorem pole_translates_card {V : Type} [AddCommGroup V] [Module E V] [Fintype V]
    [DecidableEq V]
    (hV : finrank E V = 7) (e : V) (s : Finset V)
    (hs : ∀ x : V, (univ.filter fun t : E => x - t • e ∈ s).card ≤ 8) :
    s.card ≤ 8 * Fintype.card E ^ 6 := by
  have count (t : E) : (∑ x : V, if x - t • e ∈ s then (1 : ℕ) else 0) = s.card := by
    refine (Equiv.sum_comp (Equiv.subRight (t • e))
      (fun y => if y ∈ s then (1 : ℕ) else 0)).trans ?_
    simp only [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]
  refine Nat.le_of_mul_le_mul_right ?_ (Fintype.card_pos (α := E))
  calc
    s.card * Fintype.card E =
        ∑ t : E, ∑ x : V, if x - t • e ∈ s then (1 : ℕ) else 0 := by
      simp_rw [count]
      rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ _ : V, (8 : ℕ) := by
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      rw [← Finset.card_filter]
      exact hs x
    _ = 8 * Fintype.card E ^ 6 * Fintype.card E := by
      rw [sum_const, card_univ, smul_eq_mul, Module.card_eq_pow_finrank (K := E),
        hV, pow_succ _ 6, mul_comm _ 8, mul_assoc]

variable {F : Type} [Field F] [Fintype F] [Algebra E F]

private theorem pole_matches_card (hF : finrank E F = 9) (W W' : Submodule E F)
    (hW : finrank E W = 7) (hW' : finrank E W' = 7) (h A B : F) (hA : A ≠ 0)
    (s : Finset W) (hs : ∀ x ∈ s, x.val ≠ h → B + A / (x.val - h) ∈ W') :
    s.card ≤ Fintype.card E ^ 3 + 8 * Fintype.card E ^ 6 := by
  let _ := Fintype.ofFinite W
  obtain ⟨e, he₀⟩ := finrank_pos_iff_exists_ne_zero.mp (show 0 < finrank E W by rw [hW]; decide)
  have he : e.val ≠ 0 := fun hz => he₀ (Subtype.ext hz)
  let c (x : W) := (x.val - h) / e.val
  let small (x : W) := (minpoly E (c x)).natDegree < 9
  rw [← card_filter_add_card_filter_not small]
  refine Nat.add_le_add ?_ ?_
  · have hc : Function.Injective c := by
      intro x y hxy
      exact Subtype.ext ((Equiv.subRight h).injective ((div_left_inj₀ he).mp hxy))
    rw [← card_image_of_injective _ hc]
    refine pole_small_degree_card hF _ ?_
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hx).2
  refine pole_translates_card hW e _ ?_
  intro x
  have hden (t : E) : (x - t • e).val - h = (c x - algebraMap E F t) * e.val := by
    rw [Submodule.coe_sub, Submodule.coe_smul, Algebra.smul_def, sub_right_comm, sub_mul]
    unfold c
    rw [div_mul_cancel₀ _ he]
  let T := univ.filter fun t : E => x - t • e ∈ s.filter fun y => ¬ small y
  change T.card ≤ 8
  rcases T.eq_empty_or_nonempty with hT | ⟨u, hu⟩
  · rw [hT, card_empty]
    exact Nat.zero_le _
  have hd : 9 ≤ (minpoly E (c (x - u • e))).natDegree :=
    le_of_not_gt (mem_filter.mp (mem_filter.mp hu).2).2
  change 9 ≤ (minpoly E (((x - u • e).val - h) / e.val)).natDegree at hd
  rw [hden, mul_div_cancel_right₀ _ he, sub_eq_add_neg (c x), ← map_neg, pole_degree_add] at hd
  refine pole_line_card W' hW' he hA B hd ?_
  intro t ht
  obtain ⟨hx, hn⟩ := mem_filter.mp (mem_filter.mp ht).2
  rw [← hden]
  exact hs _ hx fun hx₀ => hn (by simp [small, c, hx₀])

/-- The same bound for membership alone, with Lean's division at zero. -/
theorem simple_pole_mem_card (hF : finrank E F = 9) (W W' : Submodule E F)
    (hW : finrank E W = 7) (hW' : finrank E W' = 7) (h A B : F) (hA : A ≠ 0) :
    Nat.card {x : W // B + A / (x.val - h) ∈ W'} ≤
      Fintype.card E ^ 3 + 8 * Fintype.card E ^ 6 := by
  let _ := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact pole_matches_card hF W W' hW hW' h A B hA _ fun _ hx _ => (mem_filter.mp hx).2

end PolylogExtractors.Arc

end

/-! ## Frobenius powers and the relative constant coordinate -/

section

namespace PolylogExtractors.Arc

open Tower
local notation "𝔽" => ZMod 2

attribute [local instance] extAlg

/-- No nonconstant basis power can contribute to the constant coordinate
after Frobenius, since multiplication by a power of two is invertible modulo nine. -/
theorem ct_frobenius (j a : ℕ) (x : K (j+2)) :
    ct j (x ^ (2 ^ a : ℕ)) = (ct j x) ^ (2 ^ a : ℕ) := by
  have : CharP (K (j+2)) 2 :=
    charP_of_injective_algebraMap (algebraMap 𝔽 (K (j+2))).injective 2
  have : ExpChar (K (j+2)) 2 := .prime Nat.prime_two
  conv => lhs; rw [← (relBasis j).sum_repr x]
  rw [sum_pow_char_pow, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [smul_pow, relBasis_apply, Fin.val_zero, pow_zero, one_pow, map_smul, ct_one,
      smul_eq_mul, mul_one, ct, Module.Basis.coord_apply]
  intro i _ hi
  have h : i.val * 2 ^ a % 9 ≠ 0 := by
    intro he
    have hc : Nat.Coprime 9 (2 ^ a) := (by decide : Nat.Coprime 9 2).pow_right a
    have hd := hc.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero he)
    exact hi (Fin.ext (Nat.eq_zero_of_dvd_of_lt hd i.isLt))
  rw [smul_pow, map_smul, relBasis_apply, ← pow_mul, ct_theta_pow, ite_eq_right h, smul_zero]

end PolylogExtractors.Arc

end

/-! # Affine and simple-pole matches between slope codes -/

section

namespace PolylogExtractors.Arc

open Six Tower
local notation "𝔽" => ZMod 2

attribute [local instance] extAlg

variable {j : ℕ}

private theorem theta_independent (j : ℕ) :
    LinearIndependent (K j) (fun i : Fin 9 => alpha (j+2) ^ i.val) := by
  rw [show (fun i : Fin 9 => alpha (j+2) ^ i.val) = ⇑(relBasis j) from
    funext fun i => (relBasis_apply j i).symm]
  exact (relBasis j).linearIndependent

theorem slopeCode_finrank (z : K j) : Module.finrank (K j) (slopeCode z) = 7 :=
  code_finrank (ct_one j) (rel_finrank j) (advice_notMem_range (theta_independent j) z)

-- A binary algebra endomorphism is determined by the image of the root.
private theorem fixed_of_alpha_fixed {m : ℕ} (h : alpha j ^ (2 ^ m : ℕ) = alpha j) :
    ∀ x : K j, x ^ (2 ^ m : ℕ) = x := by
  let φ := FiniteField.frobeniusAlgHom 𝔽 (K j) ^ m
  have ev (x : K j) : φ x = x ^ (2 ^ m : ℕ) := by
    unfold φ
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card]
  have e : φ = AlgHom.id 𝔽 (K j) := by
    apply AdjoinRoot.algHom_ext
    exact (ev (alpha j)).trans h
  intro x
  rw [← ev, e]
  rfl

private theorem tower_char (j : ℕ) : CharP (K j) 2 :=
  charP_of_injective_algebraMap (algebraMap 𝔽 (K j)).injective 2

attribute [local instance] tower_char

/-- Distinct advice excludes coincidence of the two directions after Frobenius. -/
theorem slopeCode_affine_card {z z' : K j} (hz : z ≠ z') (m : ℕ)
    (a b : K (j+2)) (ha : a ≠ 0) :
    Nat.card {x : slopeCode z // a * x.val ^ (2 ^ m : ℕ) + b ∈ slopeCode z'} ≤
      (2 ^ deg j) ^ 6 := by
  rw [← Tower.card j]
  refine affine_semilinear_card (b := advice (alpha (j+2)) z)
    (b' := advice (alpha (j+2)) z') b (ct_one j) (ct_frobenius j m)
    (slopeCode_finrank z) ha ?_
  intro A B C J h
  rw [← mul_assoc (algebraMap (K j) (K (j+2)) J)] at h
  exact advice_coefficients (theta_independent j) (theta_pow_nine j) (alpha_ne j)
    m fixed_of_alpha_fixed hz h

/-- Transport the source code first. The pole bound includes division at zero. -/
theorem slopeCode_fraction_card (z z' : K j) (m : ℕ) (a b t : K (j+2)) (ha : a ≠ 0) :
    Nat.card {x : slopeCode z // b + a / (x.val ^ (2 ^ m : ℕ) - t) ∈ slopeCode z'} ≤
      (2 ^ deg j) ^ 3 + 8 * (2 ^ deg j) ^ 6 := by
  let c := advice (alpha (j+2)) z
  rw [← Tower.card j]
  refine (code_frobenius_card c (ct_frobenius j m)
    (fun y => b + a / (y - t) ∈ slopeCode z')).trans_le ?_
  exact simple_pole_mem_card (rel_finrank j) _ (slopeCode z')
    ((code_frobenius_finrank c (ct_frobenius j m)).trans (slopeCode_finrank z))
    (slopeCode_finrank z') t a b ha

end PolylogExtractors.Arc

end

/-! ## Counting a family on one fractional linear map after Frobenius -/

section

namespace PolylogExtractors.Arc

open Tower

variable {i : ℕ} {B : Type} {z z' : K i}

/-- The affine and simple-pole bounds apply to indexed matches whenever
    the first slopes are distinct. -/
theorem code_pair_bound (hz : z ≠ z') {x : B → slopeCode z} (y : B → slopeCode z')
    (hx : Function.Injective x) {m : ℕ}
    (maps : (∃ a b : K (i + 2), a ≠ 0 ∧ ∀ p, (y p).val = a * (x p).val ^ (2 ^ m : ℕ) + b) ∨
      (∃ a b t : K (i + 2), a ≠ 0 ∧ ∀ p,
        (y p).val = b + a / ((x p).val ^ (2 ^ m : ℕ) - t))) :
    Nat.card B ≤ 9 * (2 ^ deg i) ^ 6 := by
  have count (f : K (i + 2) → K (i + 2)) (hf : ∀ p, (y p).val = f (x p).val) :
      Nat.card B ≤ Nat.card {t : slopeCode z // f t.val ∈ slopeCode z'} := by
    have mem (p : B) : f (x p).val ∈ slopeCode z' := by rw [← hf]; exact (y p).property
    exact Nat.card_le_card_of_injective (fun p => ⟨x p, mem p⟩)
      (fun _ _ h => hx (congrArg Subtype.val h))
  rcases maps with ⟨a, b, ha, hab⟩ | ⟨a, b, t, ha, hab⟩
  · exact (count (fun s => a * s ^ (2 ^ m : ℕ) + b) hab).trans
      ((slopeCode_affine_card hz m a b ha).trans (Nat.le_mul_of_pos_left _ (by decide)))
  · refine (count (fun s => b + a / (s ^ (2 ^ m : ℕ) - t)) hab).trans
      ((slopeCode_fraction_card z z' m a b t ha).trans ?_)
    have : (2 ^ deg i) ^ 3 ≤ (2 ^ deg i) ^ 6 :=
      Nat.pow_le_pow_right (Nat.two_pow_pos _) (by decide)
    omega

private theorem shift_pole {F : Type} [Field F] {a b c d t : F} (hc : c ≠ 0)
    (hd : c * t + d ≠ 0) :
    (a * t + b) / (c * t + d) = a / c + (b - a / c * d) / c / (t - - (d / c)) := by
  have e : t - - (d / c) = (c * t + d) / c := by
    rw [sub_neg_eq_add, add_div, mul_div_cancel_left₀ _ hc]
  rw [e, div_div_div_cancel_right₀ hc, div_eq_iff hd, add_mul, div_mul_cancel₀ _ hd,
    mul_add, ← mul_assoc, div_mul_cancel₀ _ hc, add_assoc, add_sub_cancel]

theorem code_fractional_bound (hz : z ≠ z') {x : B → slopeCode z} (y : B → slopeCode z')
    (hx : Function.Injective x) (m : ℕ) {a b c d : K (i + 2)} (det : a * d ≠ b * c)
    (den : ∀ p, c * (x p).val ^ (2 ^ m : ℕ) + d ≠ 0)
    (eq : ∀ p, (y p).val = (a * (x p).val ^ (2 ^ m : ℕ) + b) /
      (c * (x p).val ^ (2 ^ m : ℕ) + d)) : Nat.card B ≤ 9 * (2 ^ deg i) ^ 6 := by
  apply code_pair_bound hz y hx (m := m)
  by_cases hc : c = 0
  · subst c
    rw [mul_zero] at det
    refine .inl ⟨a / d, b / d, div_ne_zero (left_ne_zero_of_mul det)
      (right_ne_zero_of_mul det), fun p => ?_⟩
    rw [eq, zero_mul, zero_add, add_div, div_mul_eq_mul_div]
  have hn : b - a / c * d ≠ 0 := by
    rw [div_mul_eq_mul_div, sub_ne_zero]
    exact fun h => det ((eq_div_iff hc).mp h).symm
  exact .inr ⟨(b - a / c * d) / c, a / c, -(d / c), div_ne_zero hn hc,
    fun p => (eq p).trans (shift_pole hc (den p))⟩

end PolylogExtractors.Arc

end

/-! ## Embedding the binary field tower using a prescribed generator -/

section

namespace PolylogExtractors.Arc

open Polynomial Tower
local notation "𝔽" => ZMod 2

variable {L : Type} [Field L]

theorem tower_degree_nine (i : ℕ) : deg (i + 2) = deg i * 9 := by
  rw [deg, deg, q, q, pow_add, ← mul_assoc]
  rfl

/-- The element of order 27·3ⁱ satisfies the trinomial defining the larger field. -/
theorem slope_root {i : ℕ} [Algebra 𝔽 L] {θ z z' : L} (h : slopePair (q i) θ z z') :
    ∃ e : K (i + 2) →+* L, e (alpha (i + 2)) = θ := by
  have eq : q (i + 2) = q i * 9 := by rw [q, q, pow_add]; rfl
  have pos := Tower.pos i
  have ne : θ ^ q (i + 2) ≠ 1 := h.2.1 _ (Tower.pos _) (by omega)
  have cube : (θ ^ q (i + 2)) ^ 3 = 1 := by
    rw [← pow_mul, show q (i + 2) * 3 = 27 * q i by omega]
    exact h.1
  have root : eval₂ (algebraMap 𝔽 L) θ (poly (i + 2)) = 0 := by
    rw [expansion, eval₂_add, eval₂_add, eval₂_X_pow, eval₂_X_pow, eval₂_one,
      deg, mul_comm 2, pow_mul]
    apply (mul_eq_zero.mp (show (θ ^ q (i + 2) - 1) *
      ((θ ^ q (i + 2)) ^ 2 + θ ^ q (i + 2) + 1) = 0 by
        calc
          _ = (θ ^ q (i + 2)) ^ 3 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr cube)).resolve_left (sub_ne_zero.mpr ne)
  exact ⟨AdjoinRoot.lift _ _ root, AdjoinRoot.lift_root _⟩

/-- The embedded finite field exhausts the fixed points of its cardinal power. -/
theorem fixed_lifts {E : Type} [Field E] [Fintype E] (f : E →+* L) {x : L}
    (h : x ^ Fintype.card E = x) : ∃ a, f a = x := by
  classical
  let s := Finset.univ.image f
  have hq : 1 < Fintype.card E := Fintype.one_lt_card
  have count : (insert x s).card ≤ Fintype.card E := by
    refine le_trans (card_le_degree_of_subset_roots (p := X ^ Fintype.card E - X)
      (Z := insert x s) ?_) (natDegree_X_pow_sub_X hq).le
    intro y hy
    rw [mem_roots (X_pow_sub_X_ne_zero hq), IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact h
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    rw [← map_pow, FiniteField.pow_card]
  have hx : x ∈ s := by
    by_contra hn
    rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ f.injective,
      Finset.card_univ] at count
    exact Nat.not_succ_le_self _ count
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hx
  exact ⟨z, hz⟩

end PolylogExtractors.Arc

end

/-! ## Counting graph matches, with the one omitted anchor restored -/

section

namespace PolylogExtractors.Arc

open Tower
local notation "𝔽" => ZMod 2

variable {L : Type} [Field L] [Algebra 𝔽 L] [Fintype L]
  {i w r : ℕ} {B : Type} [Finite B]

/-- A bound on any indexed family of graph matches. Only the first index
    has to be injective. The second slope can be chosen separately at each point. -/
theorem graph_code_card {z z' : K i} (hz : z ≠ z') {x : B → slopeCode z}
    (y : B → slopeCode z') (hx : Function.Injective x)
    {e : K (i + 2) →+* L} {T : (L × L) →+ (L × L)}
    (hw : Fintype.card L = 2 ^ w) (hr : 1 ≤ r) (hw' : 32 * r ≤ w)
    (hits : ∀ p, 2 ^ (w - r) < graphIntersection T (e (x p).val) (e (y p).val)) :
    Nat.card B ≤ 9 * (2 ^ deg i) ^ 6 + 1 := by
  classical
  by_contra! many
  obtain ⟨o⟩ := Finite.card_pos_iff.mp (show 0 < Nat.card B by omega)
  let _ : Fintype B := Fintype.ofFinite B
  let U := {p : B // p ≠ o}
  have hu : 9 * (2 ^ deg i) ^ 6 < Nat.card U := by
    rw [Nat.card_eq_fintype_card] at many ⊢
    rw [show Fintype.card U = _ from Fintype.card_subtype_compl (fun p : B => p = o),
      Fintype.card_subtype_eq]
    omega
  have size : 2 ^ deg (i + 2) < (Nat.card U) ^ 2 := by
    rw [tower_degree_nine, pow_mul]
    calc
      _ ≤ (2 ^ deg i) ^ (6 * 2) := Nat.pow_le_pow_right (Nat.two_pow_pos _) (by decide)
      _ = ((2 ^ deg i) ^ 6) ^ 2 := pow_mul _ _ _
      _ < _ := Nat.pow_lt_pow_left ((Nat.le_mul_of_pos_left _ (by decide)).trans_lt hu) (by decide)
  obtain ⟨m, maps⟩ := Image.common_map (x := fun p => (x p).val)
    (y := fun p => (y p).val) hw hr hw' (Subtype.val_injective.comp hx) hits o size
  exact hu.not_ge (code_pair_bound hz (fun p : U => y p.val)
    (x := fun p => x p.val) (hx.comp Subtype.val_injective) (m := m) maps)

end PolylogExtractors.Arc

end

/-! ## Excluding every rival slope at once -/

section

namespace PolylogExtractors.Cubic

open Tower Six
open Arc (headBits slate tag slopeCode)
local notation "𝔽" => ZMod 2

variable {w p j : ℕ}

/-- For each distinguished slope which fails the rank test, choose just
    one witnessing rival. The transpose used by the graph count is fixed. -/
theorem bad_heads (U V U' V' : Word w →ₗ[𝔽] K (big j))
    (a b : Word p) (hp : p ≤ deg j) (hab : a ≠ b) (h : Function.Surjective (U.prod V)) :
    Nat.card {x : Word (headBits j) // ∃ y : Word (headBits j),
      left (U + (times (slope j a x)).comp V) (U' + (times (slope j b y)).comp V') <
        radius j} ≤ 10 * (2 ^ deg j) ^ 6 := by
  have hz : tag j a ≠ tag j b :=
    fun e => hab (cut_injective hp ((bits j).symm.injective e))
  obtain ⟨T, hT⟩ := Arc.Image.projected_intersections U V U' V' h
  let B := {x : Word (headBits j) // ∃ y : Word (headBits j),
    left (U + (times (slope j a x)).comp V) (U' + (times (slope j b y)).comp V') < radius j}
  let code (z : K j) (x : Word (headBits j)) : slopeCode z :=
    ⟨slate z (Arc.digit j x), Arc.slate_mem_slopeCode z _⟩
  let x : B → slopeCode (tag j a) := fun u => code (tag j a) u.val
  let y : B → slopeCode (tag j b) := fun u => code (tag j b) u.property.choose
  have inj : Function.Injective x := by
    intro u v e
    exact Subtype.ext (Arc.digit_injective j (Arc.slate_injective (tag j a)
      (congrArg Subtype.val e)))
  let f : K (j + 2) →+* K (big j) := Vertex.embed (j + 2) 6
  have hits (u : B) : 2 ^ (deg (big j) - radius j) <
      graphIntersection T (f (x u).val) (f (y u).val) := by
    have e : left (U + (times (f (x u).val)).comp V)
        (U' + (times (f (y u).val)).comp V') < radius j := u.property.choose_spec
    have bound := hT (f (x u).val) (f (y u).val) (radius j - 1) (Nat.le_sub_one_of_lt e)
    rw [Six.width] at bound
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (by have := room j; omega)).trans_le bound
  refine (Arc.graph_code_card hz y inj (Tower.card _) (by unfold radius; omega)
    (room j) hits).trans ?_
  have : 0 < (2 ^ deg j) ^ 6 := Nat.pow_pos (Nat.two_pow_pos _)
  omega

end PolylogExtractors.Cubic

end
