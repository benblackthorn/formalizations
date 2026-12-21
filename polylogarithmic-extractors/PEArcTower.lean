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
