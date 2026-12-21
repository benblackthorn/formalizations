module

public import PEArcTower

public section
noncomputable section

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
