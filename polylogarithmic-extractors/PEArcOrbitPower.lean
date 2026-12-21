module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import PEArcProofRatios

public section
noncomputable section

/-! # The shared semilinear relation away from one anchor -/

section

namespace PolylogExtractors.Arc.Image

open Tower Six
local notation "𝔽" => ZMod 2

variable {L : Type} [Field L] [Algebra 𝔽 L] [Fintype L]
  {i w r : ℕ} {B : Type} [Finite B]

private theorem reciprocal_inj {U : Type} {x : U → K i} (hx : Function.Injective x)
    (a : K i) : Function.Injective (fun u => (x u - a)⁻¹) :=
  fun _ _ h => hx (sub_left_inj.mp (inv_injective h))

/-- All matches other than the chosen anchor are on a single map in the smaller field. -/
theorem common_map {x y : B → K i} {e : K i →+* L} {T : (L × L) →+ (L × L)}
    (hw : Fintype.card L = 2 ^ w) (hr : 1 ≤ r) (hw' : 32 * r ≤ w)
    (hx : Function.Injective x)
    (hits : ∀ p, 2 ^ (w - r) < graphIntersection T (e (x p)) (e (y p)))
    (o : B) (size : 2 ^ deg i < (Nat.card {p : B // p ≠ o}) ^ 2) :
    ∃ m : ℕ,
      (∃ a b : K i, a ≠ 0 ∧ ∀ p : {p : B // p ≠ o}, y p.val = a * x p.val ^ (2 ^ m : ℕ) + b) ∨
      (∃ a b t : K i, a ≠ 0 ∧ ∀ p : {p : B // p ≠ o},
        y p.val = b + a / (x p.val ^ (2 ^ m : ℕ) - t)) := by
  have ranks := fun p => graph_ranks hw (hits p)
  have hy : Function.Injective y := by
    intro p q he
    have hp := (ranks p).2
    rw [he] at hp
    exact hx (e.injective (same_source (by omega) (ranks q).1 (ranks q).2 hp))
  let U := {p : B // p ≠ o}
  let _ : Fintype U := Fintype.ofFinite U
  let X := fun p : U => (x p.val - x o)⁻¹
  let Y := fun p : U => (y p.val - y o)⁻¹
  have hX : Function.Injective X := reciprocal_inj (hx.comp Subtype.val_injective) _
  have hY : Function.Injective Y := reciprocal_inj (hy.comp Subtype.val_injective) _
  have nx (p : U) := hx.ne p.property
  have ny (p : U) := hy.ne p.property
  let A := first T (e (y o))
  have large : 3 * (8 * r) < rk A := by
    have h : w ≤ rk A + r := (ranks o).1
    omega
  have norm (p : U) :
      rk (A.comp (mult (e (Y p))) + edge T - (mult (e (X p))).comp (corner T (e (x o)))) ≤
        2 * r := by
    simp only [X, Y, map_inv₀, map_sub]
    exact normalized_rank (ranks o).2 (ranks p.val).2 (e.injective.ne
      (nx p)) (e.injective.ne (ny p))
  have rel (a b c d : U) (cd : c ≠ d) :
      rk (defect e A ((X a - X b) / (X c - X d)) ((Y a - Y b) / (Y c - Y d))) ≤ 8 * r := by
    simp only [defect, map_div₀, map_sub]
    exact differences_ratio (e.injective.comp hX) (e.injective.comp hY) norm a b c d cd
  rw [Nat.card_eq_fintype_card (α := U)] at size
  obtain ⟨m, α, β, hα, eq⟩ := affine_relation large hX hY size rel
  exact ⟨m, semilinear_of_reciprocals hα nx ny eq⟩

end PolylogExtractors.Arc.Image

end

/-! ## Two product coordinates and their common kernel -/

section

namespace PolylogExtractors.Arc
open LinearMap Module

variable {E F : Type*} [Field E] [Field F] [Algebra E F]

/-- The slopes orthogonal to both 1 and b under the product pairing defined by l. -/
@[expose] def code (l : F →ₗ[E] E) (b : F) : Submodule E F :=
  ker l ⊓ ker (l.comp (mulLeft E b))

variable {l : F →ₗ[E] E} {a b x : F}

theorem mem_code : x ∈ code l b ↔ l x = 0 ∧ l (b * x) = 0 := Iff.rfl

private theorem pair_value (q : Dual E (E × E)) (u v : E) :
    q (u, v) = q (1, 0) * u + q (0, 1) * v := by
  have h : (u, v) = u • ((1, 0) : E × E) + v • ((0, 1) : E × E) := by
    rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_zero,
      add_zero, zero_add, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm u, mul_comm v]

-- A nonzero difference of multipliers would pair with its inverse to give 1.
private theorem multiplier_eq (hl : l 1 = 1) (q : Dual E (E × E))
    (h : ∀ x, q (l x, l (b * x)) = l (a * x)) :
    algebraMap E F (q (1, 0)) + algebraMap E F (q (0, 1)) * b = a := by
  let c := algebraMap E F (q (1, 0)) + algebraMap E F (q (0, 1)) * b
  have hz (x : F) : l ((c - a) * x) = 0 := by
    rw [sub_mul, map_sub, sub_eq_zero, ← h, pair_value]
    unfold c
    rw [add_mul, mul_assoc, map_add, ← Algebra.smul_def, ← Algebra.smul_def,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  by_contra hne
  have e := hz (c - a)⁻¹
  rw [mul_inv_cancel₀ (sub_ne_zero.mpr hne), hl] at e
  exact one_ne_zero e

/-- A product functional vanishing on the code has multiplier in the span of 1 and b. -/
theorem code_annihilator (hl : l 1 = 1) (h : ∀ x ∈ code l b, l (a * x) = 0) :
    ∃ A B : E, a = algebraMap E F A + algebraMap E F B * b := by
  let f := l.prod (l.comp (mulLeft E b))
  have hm : l.comp (mulLeft E a) ∈ range f.dualMap := by
    rw [range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    unfold f
    rw [ker_prod]
    exact h
  obtain ⟨q, hq⟩ := hm
  exact ⟨q (1, 0), q (0, 1), (multiplier_eq (a := a) (b := b) hl q
    (fun x => LinearMap.congr_fun hq x)).symm⟩

/-- The two coordinates impose independent conditions when b lies outside E. -/
theorem code_finrank (hl : l 1 = 1) (hF : finrank E F = 9)
    (hb : b ∉ Set.range (algebraMap E F)) : finrank E (code l b) = 7 := by
  let f := l.prod (l.comp (mulLeft E b))
  have hs : Function.Surjective f := by
    rw [← dualMap_injective_iff, ← ker_eq_bot, ker_eq_bot']
    intro q hq
    have e := multiplier_eq (a := 0) (b := b) hl q fun x => by
      rw [zero_mul, map_zero]
      exact LinearMap.congr_fun hq x
    have hv : q (0, 1) = 0 := by
      by_contra hn
      apply hb
      refine ⟨-q (1, 0) / q (0, 1), ?_⟩
      rw [map_div₀, map_neg, div_eq_iff ((map_ne_zero _).mpr hn), mul_comm b]
      exact (eq_neg_of_add_eq_zero_right e).symm
    rw [hv, map_zero, zero_mul, add_zero] at e
    have hu := (map_eq_zero (algebraMap E F)).mp e
    apply LinearMap.ext
    rintro ⟨u, v⟩
    rw [pair_value, hu, hv, zero_mul, zero_mul, add_zero, LinearMap.zero_apply]
  have : FiniteDimensional E F := Module.finite_of_finrank_eq_succ hF
  have hr := f.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hs, finrank_top, finrank_prod, finrank_self, hF] at hr
  rw [code, ← ker_prod]
  change finrank E (ker f) = 7
  omega

end PolylogExtractors.Arc

end

/-! ## Counting word indices by their slopes in the relative field -/

section

namespace PolylogExtractors.Arc

open Six Tower

attribute [local instance] extAlg

variable {p j : ℕ}

/-- The quotient selects a window and the remainder selects its bit. -/
theorem digit_injective (j : ℕ) : Function.Injective (digit j) := by
  intro x y h
  funext k
  let i : Fin 7 := ⟨k.val / deg j, (Nat.div_lt_iff_lt_mul (degree_pos j)).mpr k.isLt⟩
  have e : cut _ (deg j) (i.val * deg j) x = cut _ (deg j) (i.val * deg j) y :=
    (bits j).symm.injective (congrFun h i)
  have d := congrFun e ⟨k.val % deg j, Nat.mod_lt _ (degree_pos j)⟩
  have pos : i.val * deg j + k.val % deg j = k.val := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  change PolylogExtractors.digit x (i.val * deg j + k.val % deg j) =
    PolylogExtractors.digit y (i.val * deg j + k.val % deg j) at d
  rwa [pos, Window.get, Window.get] at d

/-- The two orthogonality conditions for a fixed advice value. -/
@[expose] def slopeCode (z : K j) : Submodule (K j) (K (j+2)) :=
  code (ct j) (advice (alpha (j+2)) z)

theorem slate_mem_slopeCode (z : K j) (v : Fin 7 → K j) : slate z v ∈ slopeCode z :=
  mem_code.mpr ⟨ct_slate z v, ct_advice_mul_slate z v⟩

end PolylogExtractors.Arc

end

/-! ## Affine matches after a Frobenius power -/

section

namespace PolylogExtractors.Arc
open Module

variable {E F : Type*} [Field E] [Field F] [Algebra E F]
  {l : F →ₗ[E] E} {m : ℕ}

theorem frobenius_mem_code_iff {b x : F}
    (hf : ∀ x, l (x ^ (2 ^ m : ℕ)) = l x ^ (2 ^ m : ℕ)) :
    x ^ (2 ^ m : ℕ) ∈ code l (b ^ (2 ^ m : ℕ)) ↔ x ∈ code l b := by
  have hn : (2 ^ m : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  rw [mem_code, ← mul_pow, hf, hf, pow_eq_zero_iff hn, pow_eq_zero_iff hn, mem_code]

section Frobenius
variable [Fintype F] [CharP F 2]

/-- Frobenius takes the code bijectively onto the code with transformed parameter. -/
theorem code_frobenius_bijOn (b : F)
    (hf : ∀ x, l (x ^ (2 ^ m : ℕ)) = l x ^ (2 ^ m : ℕ)) :
    Set.BijOn (fun x : F => x ^ (2 ^ m : ℕ)) (code l b) (code l (b ^ (2 ^ m : ℕ))) := by
  have : ExpChar F 2 := .prime Nat.prime_two
  have hi : Function.Injective (fun x : F => x ^ (2 ^ m : ℕ)) :=
    (iterateFrobenius F 2 m).injective
  refine ⟨fun _ hx => (frobenius_mem_code_iff hf).mpr hx, hi.injOn, ?_⟩
  intro y hy
  obtain ⟨x, rfl⟩ := Finite.surjective_of_injective hi y
  exact ⟨x, (frobenius_mem_code_iff hf).mp hy, rfl⟩

/-- Transport an arbitrary test, including a pole condition, to the transformed code. -/
theorem code_frobenius_card (b : F)
    (hf : ∀ x, l (x ^ (2 ^ m : ℕ)) = l x ^ (2 ^ m : ℕ)) (P : F → Prop) :
    Nat.card {x : code l b // P (x.val ^ (2 ^ m : ℕ))} =
      Nat.card {y : code l (b ^ (2 ^ m : ℕ)) // P y.val} := by
  let e : code l b ≃ code l (b ^ (2 ^ m : ℕ)) := (code_frobenius_bijOn b hf).equiv
  exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

theorem code_frobenius_finrank [Fintype E] (b : F)
    (hf : ∀ x, l (x ^ (2 ^ m : ℕ)) = l x ^ (2 ^ m : ℕ)) :
    finrank E (code l (b ^ (2 ^ m : ℕ))) = finrank E (code l b) := by
  let e : code l b ≃ code l (b ^ (2 ^ m : ℕ)) := (code_frobenius_bijOn b hf).equiv
  have hc := Nat.card_congr e.symm
  rw [Module.natCard_eq_pow_finrank (K := E), Module.natCard_eq_pow_finrank
    (K := E) (V := code l b),
    Nat.card_eq_fintype_card (α := E)] at hc
  exact Nat.pow_right_injective Fintype.one_lt_card hc

end Frobenius

variable [Fintype E] [Fintype F]

-- Subtract one match to inject all matches into a proper subspace of W.
private theorem affine_card_of_not_le (W W' : Submodule E F) (hW : finrank E W = 7)
    (a d : F) (h : ¬ W ≤ W'.comap (LinearMap.mulLeft E a)) :
    Nat.card {x : W // a * x.val + d ∈ W'} ≤ Fintype.card E ^ 6 := by
  let U := W ⊓ W'.comap (LinearMap.mulLeft E a)
  have hu : finrank E U < finrank E W :=
    Submodule.finrank_lt_finrank_of_lt (inf_lt_left.mpr h)
  rw [hW] at hu
  have bound : Nat.card U ≤ Fintype.card E ^ 6 := by
    rw [Module.natCard_eq_pow_finrank (K := E), Nat.card_eq_fintype_card]
    exact Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_lt_succ hu)
  let S := {x : W // a * x.val + d ∈ W'}
  change Nat.card S ≤ _
  rcases isEmpty_or_nonempty S with hS | ⟨⟨y⟩⟩
  · rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  have hsub (x : S) : x.val.val - y.val.val ∈ U := by
    refine ⟨W.sub_mem x.val.property y.val.property, ?_⟩
    change a * (x.val.val - y.val.val) ∈ W'
    rw [mul_sub, ← add_sub_add_right_eq_sub _ _ d]
    exact W'.sub_mem x.property y.property
  refine (Nat.card_le_card_of_injective (fun x : S => (⟨_, hsub x⟩ : U)) ?_).trans bound
  intro x z hxz
  exact Subtype.ext (Subtype.ext (sub_left_inj.mp (congrArg Subtype.val hxz)))

/-- Four independent products prevent a nonzero multiplier from taking the whole
transformed code into the target. Each affine translate has at most |E|^6 matches. -/
theorem affine_semilinear_card [CharP F 2] {b b' a : F} (d : F) (hl : l 1 = 1)
    (hf : ∀ x, l (x ^ (2 ^ m : ℕ)) = l x ^ (2 ^ m : ℕ))
    (hW : finrank E (code l b) = 7) (ha : a ≠ 0)
    (hind : ∀ A B C J : E, algebraMap E F A + algebraMap E F B * b' +
      algebraMap E F C * b ^ (2 ^ m : ℕ) + algebraMap E F J * (b' * b ^ (2 ^ m : ℕ)) = 0 →
      A = 0 ∧ B = 0 ∧ C = 0 ∧ J = 0) :
    Nat.card {x : code l b // a * x.val ^ (2 ^ m : ℕ) + d ∈ code l b'} ≤
      Fintype.card E ^ 6 := by
  rw [code_frobenius_card b hf (fun y => a * y + d ∈ code l b')]
  refine affine_card_of_not_le _ _ ((code_frobenius_finrank b hf).trans hW) a d ?_
  intro h
  let c := b ^ (2 ^ m : ℕ)
  have hm (x : F) (hx : x ∈ code l c) : a * x ∈ code l b' := h hx
  obtain ⟨A, B, hu⟩ := code_annihilator (a := a) (b := c) hl fun x hx =>
    (mem_code.mp (hm x hx)).1
  obtain ⟨C, J, hv⟩ := code_annihilator (a := b' * a) (b := c) hl fun x hx => by
    rw [mul_assoc]
    exact (mem_code.mp (hm x hx)).2
  obtain ⟨_, hA, _, hB⟩ := hind (-C) A (-J) B (by
    rw [map_neg, map_neg, neg_mul, add_right_comm (-(algebraMap E F C)), add_assoc,
      ← neg_add, ← hv, mul_comm (algebraMap E F A) b', mul_left_comm (algebraMap E F B) b',
      ← mul_add, ← hu, neg_add_cancel])
  apply ha
  rw [hu, hA, hB, map_zero, zero_mul, add_zero]

end PolylogExtractors.Arc

end

/-! ## Frobenius on the part of advice in the cubic subalgebra -/

section

namespace PolylogExtractors.Arc.Orbit

variable {E F : Type*} [Field E] [Field F] [Algebra E F]
local notation "ι" => algebraMap E F

/-- The two terms of the advice with degrees divisible by three. -/
@[expose] def cubicPart (θ : F) (z : E) : F := θ ^ 3 + ι z * θ ^ 6

theorem cubicPart_mem (θ : F) (z : E) : cubicPart θ z ∈ Algebra.adjoin E {θ ^ 3} := by
  have h := Algebra.self_mem_adjoin_singleton E (θ ^ 3)
  have h₆ : θ ^ 6 ∈ Algebra.adjoin E {θ ^ 3} := by
    simpa only [← pow_mul] using pow_mem h 2
  exact add_mem h (mul_mem (Subalgebra.algebraMap_mem _ z) h₆)

theorem advice_eq (θ : F) (z : E) : advice θ z = θ + cubicPart θ z := add_assoc ..

variable [CharP F 2] {θ : F} {a z z' A B C J : E} {m : ℕ}

private theorem cubicPart_pow (θ : F) (z : E) (m : ℕ) :
    cubicPart θ z ^ (2 ^ m : ℕ) =
      (θ ^ 3) ^ (2 ^ m : ℕ) + ι (z ^ (2 ^ m : ℕ)) * (θ ^ 6) ^ (2 ^ m : ℕ) := by
  rw [cubicPart, add_pow_char_pow, mul_pow, map_pow]

/-- When the residue is two, the first term moves to degree six and the second to three. -/
theorem residue_two (li : LinearIndependent E (fun i : Fin 9 => θ ^ i.val))
    (hθ : θ ^ 9 = ι a) (ha : a ≠ 0) (hr : 2 ^ m % 3 = 2)
    (h : ι B + ι J * cubicPart θ z ^ (2 ^ m : ℕ) = 0) : B = 0 ∧ J = 0 := by
  let N : ℕ := 2 ^ m
  have hc : (θ ^ 3) ^ 3 = ι a := by rw [← pow_mul]; exact hθ
  have hs : (θ ^ 3) ^ 2 = θ ^ 6 := by rw [← pow_mul]
  have ht : (θ ^ 3) ^ N = ι (a ^ (N / 3)) * θ ^ 6 := by
    rw [reduce_cube (θ ^ 3) N, hc, hr, hs, map_pow]
  have hu : (θ ^ 6) ^ N = ι (a ^ (2 * N / 3)) * θ ^ 3 := by
    have hr' : 2 * N % 3 = 1 := by change N % 3 = 2 at hr; omega
    rw [← hs, ← pow_mul (θ ^ 3), reduce_cube (θ ^ 3) (2 * N), hc, hr', pow_one, map_pow]
  rw [cubicPart_pow, ht, hu] at h
  obtain ⟨hB, _, _, hJ⟩ := sparse li B 0 (J * z ^ N * a ^ (2 * N / 3)) (J * a ^ (N / 3))
    (by rw [← h]; simp only [map_zero, map_mul]; ring1)
  exact ⟨hB, (mul_eq_zero.mp hJ).resolve_right (pow_ne_zero _ ha)⟩

private theorem scale_one {k : E} (hk : ι k ≠ 0) (hC : C ≠ 0)
    (h₁ : B + C * k = 0) (h₃ : B + C * k ^ 3 = 0) : k = 1 := by
  have he : k ^ 3 = k := mul_left_cancel₀ hC (add_left_cancel (h₃.trans h₁.symm))
  have hs : ι k ^ 2 = (1 : F) ^ 2 := by
    apply mul_right_cancel₀ hk
    rw [← pow_succ, ← map_pow, he, one_pow, one_mul]
  exact (algebraMap E F).injective ((CharTwo.sq_inj.mp hs).trans (map_one ι).symm)

/-- In a nontrivial relation the linear coefficient makes the scale a scalar.
The cubic coefficient forces that scalar to be one. -/
theorem residue_one (li : LinearIndependent E (fun i : Fin 9 => θ ^ i.val))
    (hfix : θ ^ (2 ^ m : ℕ) = θ → ∀ x : F, x ^ (2 ^ m : ℕ) = x) (hz : z ≠ z')
    {s : F} (hs : s ≠ 0) (ht : θ ^ (2 ^ m : ℕ) = s * θ)
    (h₁ : ι B + ι C * s = 0)
    (h₀ : ι A + ι B * cubicPart θ z' + ι C * cubicPart θ z ^ (2 ^ m : ℕ) = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  by_cases hC : C = 0
  · have hB : B = 0 := by simpa [hC] using h₁
    exact ⟨by simpa [hC, hB] using h₀, hB, hC⟩
  let k := -B / C
  have hk : s = ι k := by
    rw [show k = -B / C from rfl, map_div₀, map_neg, eq_div_iff ((map_ne_zero ι).mpr hC),
      mul_comm, ← add_eq_zero_iff_eq_neg, add_comm]
    exact h₁
  rw [hk] at hs ht h₁
  have hb : B + C * k = 0 := by rwa [← map_mul, ← map_add, map_eq_zero] at h₁
  rw [cubicPart_pow, pow_right_comm θ 3, pow_right_comm θ 6, ht,
    mul_pow, mul_pow, cubicPart] at h₀
  obtain ⟨_, _, h₃, h₆⟩ := sparse li A 0 (B + C * k ^ 3)
    (B * z' + C * z ^ (2 ^ m : ℕ) * k ^ 6) (by
      rw [← h₀]
      simp only [map_zero, map_add, map_mul, map_pow]
      ring1)
  have he := scale_one hs hC hb h₃
  rw [he, map_one, one_mul] at ht
  have hzpow : z ^ (2 ^ m : ℕ) = z := (algebraMap E F).injective (by
    rw [map_pow]
    exact hfix ht (ι z))
  rw [he, mul_one] at hb
  rw [he, one_pow, mul_one, hzpow] at h₆
  apply False.elim
  apply hz
  apply mul_left_cancel₀ hC
  apply add_left_cancel (a := B * z')
  rw [h₆, ← add_mul, hb, zero_mul]

end PolylogExtractors.Arc.Orbit

end
