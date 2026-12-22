module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Ring.Basic
public import PEArcTowerBasis

public section
noncomputable section

/-! # Coefficients of advice in the nine independent powers -/

section

namespace PolylogExtractors.Arc

variable {E F : Type*} [Field E] [Field F] [Algebra E F]
local notation "ι" => algebraMap E F

/-- The element that encodes the advice in the extension field. -/
@[expose] def advice (θ : F) (z : E) : F := θ + θ ^ 3 + ι z * θ ^ 6

variable {θ : F} {a : E}

namespace Orbit

private theorem nine (li : LinearIndependent E (fun i : Fin 9 => θ ^ i.val))
    (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : E)
    (h : ι a₀ + ι a₁ * θ + ι a₂ * θ ^ 2 + ι a₃ * θ ^ 3 + ι a₄ * θ ^ 4 +
      ι a₅ * θ ^ 5 + ι a₆ * θ ^ 6 + ι a₇ * θ ^ 7 + ι a₈ * θ ^ 8 = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0 ∧ a₅ = 0 ∧ a₆ = 0 ∧ a₇ = 0 ∧ a₈ = 0 := by
  let c : Fin 9 → E := ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈]
  have hs : ∑ i : Fin 9, c i • θ ^ i.val = 0 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Algebra.smul_def, ← add_assoc]
    change ι a₀ * θ ^ 0 + ι a₁ * θ ^ 1 + ι a₂ * θ ^ 2 + ι a₃ * θ ^ 3 + ι a₄ * θ ^ 4 +
      ι a₅ * θ ^ 5 + ι a₆ * θ ^ 6 + ι a₇ * θ ^ 7 + ι a₈ * θ ^ 8 = 0
    rw [pow_zero, mul_one, pow_one]
    exact h
  have hc := Fintype.linearIndependent_iff.mp li c hs
  exact ⟨hc 0, hc 1, hc 2, hc 3, hc 4, hc 5, hc 6, hc 7, hc 8⟩

theorem sparse (li : LinearIndependent E (fun i : Fin 9 => θ ^ i.val))
    (u v w t : E) (h : ι u + ι v * θ + ι w * θ ^ 3 + ι t * θ ^ 6 = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 ∧ t = 0 := by
  obtain ⟨hu, hv, _, hw, _, _, ht, _, _⟩ := nine li u v 0 w 0 0 t 0 0 (by simpa using h)
  exact ⟨hu, hv, hw, ht⟩

theorem reduce_cube (x : F) (n : ℕ) : x ^ n = (x ^ 3) ^ (n / 3) * x ^ (n % 3) := by
  rw [← pow_mul, ← pow_add, add_comm, Nat.mod_add_div]

private theorem expand (hθ : θ ^ 9 = ι a) {x : F}
    (hx : x ∈ Algebra.adjoin E {θ ^ 3}) :
    ∃ u v w : E, x = ι u + ι v * θ ^ 3 + ι w * θ ^ 6 := by
  change x ∈ (Algebra.adjoin E {θ ^ 3}).toSubmodule at hx
  rw [Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.mp hy
    have hc : (θ ^ 3) ^ 3 = ι a := by rw [← pow_mul]; exact hθ
    rw [reduce_cube (θ ^ 3) n, hc, ← map_pow]
    rcases show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega with h | h | h
    · exact ⟨a ^ (n / 3), 0, 0, by simp [h]⟩
    · exact ⟨0, a ^ (n / 3), 0, by simp [h]⟩
    · refine ⟨0, 0, a ^ (n / 3), ?_⟩
      rw [h, ← pow_mul]
      simp
  | zero => exact ⟨0, 0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, v, w, rfl⟩ := hx
    obtain ⟨r, s, t, rfl⟩ := hy
    exact ⟨u + r, v + s, w + t, by simp only [map_add]; ring1⟩
  | smul c x _ hx =>
    obtain ⟨u, v, w, rfl⟩ := hx
    exact ⟨c * u, c * v, c * w, by simp only [Algebra.smul_def, map_mul]; ring1⟩

/-- Group the nine coordinates by degree modulo three. -/
theorem split (li : LinearIndependent E (fun i : Fin 9 => θ ^ i.val)) (hθ : θ ^ 9 = ι a)
    {x y w : F} (hx : x ∈ Algebra.adjoin E {θ ^ 3}) (hy : y ∈ Algebra.adjoin E {θ ^ 3})
    (hw : w ∈ Algebra.adjoin E {θ ^ 3}) (h : x + y * θ + w * θ ^ 2 = 0) :
    x = 0 ∧ y = 0 ∧ w = 0 := by
  obtain ⟨u, v, t, rfl⟩ := expand hθ hx
  obtain ⟨p, q, r, rfl⟩ := expand hθ hy
  obtain ⟨l, m, n, rfl⟩ := expand hθ hw
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    nine li u p l v q m t r n (by rw [← h]; ring1)
  simp

end Orbit

theorem advice_notMem_range (li : LinearIndependent E (fun i : Fin 9 => θ ^ i.val)) (z : E) :
    advice θ z ∉ Set.range (algebraMap E F) := by
  rintro ⟨s, hs⟩
  have h := Orbit.sparse li (-s) 1 1 z (by
    rw [map_neg, map_one, hs, advice]
    ring1)
  exact one_ne_zero h.2.1

end PolylogExtractors.Arc

end

/-! ## Seven free coordinates for the slope with fixed advice -/

section

namespace PolylogExtractors.Arc

open Tower
local notation "𝔽" => ZMod 2

attribute [local instance] extAlg

variable {j : ℕ}

/-- Use degrees one through seven for the input and set the eighth
coefficient to the sixth plus the advice times the third. -/
@[expose] def slate (z : K j) : (Fin 7 → K j) →ₗ[𝔽] K (j+2) where
  toFun v := (∑ h : Fin 7, v h • (alpha (j+2) ^ (h.val + 1))) +
    (v 5 + z * v 2) • (alpha (j+2) ^ 8)
  map_add' v w := by
    simp only [Pi.add_apply, mul_add, add_add_add_comm (v 5) (w 5), add_smul,
      Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  map_smul' c v := by
    rcases Bit.cases c with rfl | rfl <;> simp

theorem slate_apply (z : K j) (v : Fin 7 → K j) :
    slate z v =
      (∑ h : Fin 7, Vertex.embed j 2 (v h) * alpha (j+2) ^ (h.val + 1)) +
        Vertex.embed j 2 (v 5 + z * v 2) * alpha (j+2) ^ 8 := rfl

private theorem slate_coord (z : K j) (v : Fin 7 → K j) (i : Fin 9) :
    (relBasis j).coord i (slate z v) =
      (Fin.cons 0 (Fin.snoc v (v 5 + z * v 2)) : Fin 9 → K j) i := by
  refine (congrArg ((relBasis j).coord i) ?_).trans ((relBasis j).coord_equivFun_symm i _)
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_succ, Fin.cons_zero,
    zero_smul, zero_add, Fin.sum_univ_castSucc]
  simp only [Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, relBasis_apply,
    Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  rfl

theorem slate_injective (z : K j) : Function.Injective (slate z) := by
  intro v w e
  funext h
  have he := congrArg ((relBasis j).coord h.castSucc.succ) e
  simpa only [slate_coord, Fin.cons_succ, Fin.snoc_castSucc] using he

theorem ct_slate (z : K j) (v : Fin 7 → K j) : ct j (slate z v) = 0 := by
  rw [ct, slate_coord, Fin.cons_zero]

/-- Only the complementary basis power reaches degree nine. -/
private theorem ct_shift_coord (x : K (j+2)) (n : ℕ) (i : Fin 9) (h : n + i.val = 9) :
    ct j (alpha (j+2) ^ n * x) = (relBasis j).coord i x * alpha j := by
  conv => lhs; rhs; rhs; rw [← (relBasis j).sum_repr x]
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [relBasis_apply, Algebra.mul_smul_comm, ← pow_add, h, map_smul, ct_theta_pow,
      ite_eq_left (by decide), show 9 / 9 = 1 by rfl, pow_one, smul_eq_mul,
      Module.Basis.coord_apply]
  intro k _ hk
  have hn : (n + k.val) % 9 ≠ 0 := by omega
  rw [relBasis_apply, Algebra.mul_smul_comm, ← pow_add, map_smul, ct_theta_pow,
    ite_eq_right hn, smul_zero]

theorem ct_advice_mul_slate (z : K j) (v : Fin 7 → K j) :
    ct j (advice (alpha (j+2)) z * slate z v) = 0 := by
  have h₁ := ct_shift_coord (slate z v) 1 (Fin.last 7).succ rfl
  rw [pow_one] at h₁
  have h₃ := ct_shift_coord (slate z v) 3 (5 : Fin 7).castSucc.succ rfl
  have h₆ := ct_shift_coord (slate z v) 6 (2 : Fin 7).castSucc.succ rfl
  rw [advice, ← Algebra.smul_def, add_mul, add_mul, Algebra.smul_mul_assoc,
    map_add, map_add, map_smul, smul_eq_mul, h₁, h₃, h₆]
  simp only [slate_coord, Fin.cons_succ, Fin.snoc_last, Fin.snoc_castSucc]
  rw [add_assoc, ← mul_assoc, ← add_mul, ZModModule.add_self]

end PolylogExtractors.Arc

end

/-! ## Reading seven field coordinates and a tag -/

section

namespace PolylogExtractors.Arc

open Tower
local notation "𝔽" => ZMod 2

/-- The (7u) bits before the data blocks. -/
@[expose] def headBits (j : ℕ) := 7*deg j

variable {p l j d : ℕ}

/-- The ambient data word may have an unused suffix. -/
@[expose] def head (j l : ℕ) : Word l →ₗ[𝔽] Word (headBits j) := Six.cut l _ 0

/-- Decode the header as seven consecutive field elements of `K j`. -/
@[expose] def digit (j : ℕ) : Word (headBits j) →ₗ[𝔽] (Fin 7 → K j) :=
  LinearMap.pi fun i => (bits j).symm.toLinearMap.comp
    (Six.cut _ _ (i.val * deg j))

/-- Read the initial field element of the advice word. -/
@[expose] def tag (j : ℕ) (z : Word p) : K j :=
  (bits j).symm (Six.cut _ (deg j) 0 z)

end PolylogExtractors.Arc

end

/-! ## The one-rival key from the cubed field label -/

section

namespace PolylogExtractors.Cubic

open Tower
open Arc (head headBits slate tag)
local notation "𝔽" => ZMod 2

/-- Six further cubic extensions make the field wide enough for the rank test. -/
@[expose] def big (j : ℕ) := (j + 2) + 6

/-- Bias exponent for a fixed slope, sixteen times the base field degree. -/
@[expose] def precision (j : ℕ) := 16 * deg j
/-- Minimum residual rank used to obtain the cubic bias bound. -/
@[expose] def radius (j : ℕ) := 8 * precision j + 4
/-- Bits required for the header and three full extension-field elements. -/
@[expose] def needed (j : ℕ) := headBits j + 3 * deg (big j)

theorem width (j : ℕ) : deg (big j) = 6561 * deg j := by
  rw [big, Nat.add_assoc, deg, deg, q, q, pow_add, ← mul_assoc, mul_comm 6561]
  rfl

theorem room (j : ℕ) : 32 * radius j ≤ deg (big j) := by
  rw [width, radius, precision]
  have := degree_pos j
  omega

variable {p l : ℕ}

/-- Decode extension-field block `i` after the seven-element header. -/
@[expose] def data (j l i : ℕ) : Word l →ₗ[𝔽] K (big j) :=
  (bits (big j)).symm.toLinearMap.comp
    (Six.cut _ _ (headBits j + i * deg (big j)))

/-- Embed the slope determined by the advice tag and seven header digits. -/
@[expose] def slope (j : ℕ) (z : Word p) (v : Word (headBits j)) : K (big j) :=
  Vertex.embed (j + 2) 6 (slate (tag j z) (Arc.digit j v))

/-- Linear form `X + x*Y` on the first two data blocks. -/
@[expose] def graph (j l : ℕ) (x : K (big j)) : Word l →ₗ[𝔽] K (big j) :=
  data j l 0 + (Six.times x).comp (data j l 1)

/-- Read `d` binary coordinates from the start of the extension-field representation. -/
@[expose] def project (j d : ℕ) : K (big j) →ₗ[𝔽] Word d :=
  (Six.cut _ _ 0).comp (bits (big j)).toLinearMap

/-- Project the third block times the cube of `X + x*Y`. -/
@[expose] def fixed (j d : ℕ) (x : K (big j)) (w : Word l) : Word d :=
  project j d (data j l 2 w * graph j l x w ^ 3)

/-- The first block supplies the slope, the last three supply X, Y and B. -/
@[expose] def eval (j d : ℕ) (w : Word l) (z : Word p) : Word d :=
  fixed j d (slope j z (head j l w)) w

end PolylogExtractors.Cubic

end

/-! ## Ranks from graph intersections for an arbitrary additive map -/

section

namespace PolylogExtractors.Arc.Image

open LinearMap Six Module
local notation "𝔽" => ZMod 2

variable {L : Type} [Field L] [Algebra 𝔽 L]

/-- Binary multiplication by a scalar of the larger field. -/
abbrev mult (x : L) := mulLeft 𝔽 x

/-- Restrict `T` to the graph parametrized by `u ↦ (u, y*u)`. -/
abbrev track (T : (L × L) →+ (L × L)) (y : L) :=
  (T.toZModLinearMap 2).comp (LinearMap.id.prod (mult y))

/-- First coordinate of `T` along the graph of multiplication by `y`. -/
abbrev first (T : (L × L) →+ (L × L)) (y : L) :=
  (fst 𝔽 L L).comp (track T y)

/-- Second coordinate of `T` along the graph of multiplication by `y`. -/
abbrev second (T : (L × L) →+ (L × L)) (y : L) :=
  (snd 𝔽 L L).comp (track T y)

/-- Vanishing says that the output is on the target graph. -/
abbrev residual (T : (L × L) →+ (L × L)) (x y : L) :=
  second T y - (mult x).comp (first T y)

variable [Fintype L] {w r : ℕ} {x x₀ y : L} {T : (L × L) →+ (L × L)}

/-- Count the distinct first coordinates, independent of how many graph points map to each. -/
theorem graph_ranks (hw : Fintype.card L = 2 ^ w)
    (h : 2 ^ (w - r) < graphIntersection T x y) :
    w ≤ rk (first T y) + r ∧ rk (residual T x y) ≤ r := by
  classical
  let S := (ker (residual T x y)).map (first T y)
  have mem (a : L) (ha : ∃ b, T (b, y * b) = (a, x * a)) : a ∈ S := by
    obtain ⟨b, hb⟩ := ha
    have h₁ : first T y b = a := congrArg Prod.fst hb
    have h₂ : second T y b = x * a := congrArg Prod.snd hb
    refine ⟨b, mem_ker.mpr ?_, h₁⟩
    change second T y b - x * first T y b = 0
    rw [h₁, h₂, sub_self]
  have hc : graphIntersection T x y ≤ Nat.card S :=
    Nat.card_le_card_of_injective (fun p => ⟨p.val, mem _ p.property⟩)
      (fun _ _ he => Subtype.ext (congrArg (fun s : S => s.val) he))
  have large := h.trans_le hc
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := 𝔽), ZMod.card] at large
  have hs := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp large
  have hf : finrank 𝔽 S ≤ rk (first T y) := Submodule.finrank_mono map_le_range
  have hk : finrank 𝔽 S ≤ finrank 𝔽 (ker (residual T x y)) := Submodule.finrank_map_le _ _
  have dim : finrank 𝔽 L = w := by
    rw [Module.card_eq_pow_finrank (K := 𝔽), ZMod.card] at hw
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hw
  have hr := (residual T x y).finrank_range_add_finrank_ker
  unfold rk at *
  omega

/-- Two distinct target graphs cannot each have a large match with the same source graph. -/
theorem same_source (hw : 3 * r < w) (hf : w ≤ rk (first T y) + r)
    (h₀ : rk (residual T x₀ y) ≤ r) (h : rk (residual T x y) ≤ r) : x = x₀ := by
  by_contra ne
  have inj : Function.Injective (mult (x - x₀)) :=
    fun _ _ e => mul_left_cancel₀ (sub_ne_zero.mpr ne) e
  have eq : residual T x₀ y - residual T x y = (mult (x - x₀)).comp (first T y) := by
    rw [residual, residual, sub_sub_sub_cancel_left]
    exact LinearMap.ext fun a => (sub_mul x x₀ (first T y a)).symm
  have b := (rk_sub _ _).trans (Nat.add_le_add h₀ h)
  rw [eq, rk_comp_inj _ inj] at b
  omega

end PolylogExtractors.Arc.Image

end

/-! ## Passing from linear labels to the graphs of their row spaces -/

section

namespace PolylogExtractors.Arc.Image

open LinearMap Module Six Tower
local notation "𝔽" => ZMod 2

variable {L : Type} [Field L] [Algebra 𝔽 L]

/-- Any product pairing from a nonzero binary functional suffices. -/
theorem product_pairing (L : Type) [Field L] [Algebra 𝔽 L] [Fintype L] :
    ∃ J : L ≃ₗ[𝔽] Dual 𝔽 L, ∀ x a b, J (x * a) b = J a (x * b) := by
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one 𝔽 (one_ne_zero : (1 : L) ≠ 0)
  let J : L →ₗ[𝔽] Dual 𝔽 L :=
    { toFun := fun a => φ.comp (mult a)
      map_add' := fun a b => LinearMap.ext fun c => by
        change φ ((a + b) * c) = φ (a * c) + φ (b * c)
        rw [add_mul, map_add]
      map_smul' := fun a b => LinearMap.ext fun c => by
        change φ ((a • b) * c) = a • φ (b * c)
        rw [smul_mul_assoc, map_smul] }
  have inj : Function.Injective J := by
    intro a b h
    by_contra hn
    have zero : J (a - b) = 0 := by rw [map_sub, h, sub_self]
    have eq : φ ((a - b) * (a - b)⁻¹) = 0 := LinearMap.congr_fun zero _
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr hn), hφ] at eq
    exact one_ne_zero eq
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq J inj (by rw [Subspace.dual_finrank_eq]), ?_⟩
  intro x a b
  change φ (x * a * b) = φ (a * (x * b))
  rw [mul_comm x a, mul_assoc]

variable (J : L ≃ₗ[𝔽] Dual 𝔽 L)

/-- Pair two field coordinates with the corresponding dual rows supplied by `J`. -/
abbrev pairRow (p : L × L) :=
  (J p.1).comp (fst 𝔽 L L) + (J p.2).comp (snd 𝔽 L L)

/-- Recover both field coordinates by restricting the functional to the two axes. -/
abbrev pairRead (φ : Dual 𝔽 (L × L)) :=
  (J.symm (φ.comp (inl 𝔽 L L)), J.symm (φ.comp (inr 𝔽 L L)))

/-- Apply the transpose in the product coordinates. -/
@[expose] def transposePair (Y : L × L →ₗ[𝔽] L × L) : (L × L) →+ (L × L) :=
  AddMonoidHom.mk' (fun p => pairRead J ((pairRow J p).comp Y)) fun a b => by
    have eq : pairRow J (a + b) = pairRow J a + pairRow J b := by
      simp only [pairRow, Prod.fst_add, Prod.snd_add, map_add, add_comp, add_add_add_comm]
    rw [eq]
    simp only [pairRead, add_comp, map_add, Prod.mk_add_mk]

theorem pairRow_graph (hJ : ∀ x a b, J (x * a) b = J a (x * b)) (x a : L) :
    pairRow J (a, x * a) = (J a).comp (row (mult x)) := by
  apply LinearMap.ext
  intro p
  change J a p.1 + J (x * a) p.2 = J a (p.1 + x * p.2)
  rw [hJ, map_add]

theorem pairRead_graph (hJ : ∀ x a b, J (x * a) b = J a (x * b)) (x : L) (φ : Dual 𝔽 L) :
    pairRead J (φ.comp (row (mult x))) = (J.symm φ, x * J.symm φ) := by
  have first : (φ.comp (row (mult x))).comp (inl 𝔽 L L) = φ := by
    apply LinearMap.ext
    intro a
    change φ (a + x * 0) = φ a
    rw [mul_zero, add_zero]
  have second : (φ.comp (row (mult x))).comp (inr 𝔽 L L) = J (x * J.symm φ) := by
    apply LinearMap.ext
    intro a
    change φ (0 + x * a) = J (x * J.symm φ) a
    rw [zero_add, hJ, J.apply_symm_apply]
  rw [pairRead, first, second, J.symm_apply_apply]

end PolylogExtractors.Arc.Image

end
