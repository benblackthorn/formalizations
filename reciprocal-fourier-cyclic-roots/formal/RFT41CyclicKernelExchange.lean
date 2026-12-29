module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- Complement identity for a cyclic group of order n. The argument uses (1 : ZMod n).val = 1,
with no assumption on a table of masks or its size. -/
noncomputable section
namespace RF.T41.Cyclic
open scoped Matrix ComplexConjugate ComplexOrder

variable {n : ℕ} [NeZero n]

/-- Fourier matrix restricted to the given row and column subsets. -/
@[expose] def physical {E : Type*} [CommRing E] (q : E) (B U : Finset (ZMod n)) :
    Matrix ↥B ↥U E :=
  Matrix.of fun i k => q ^ (i.val.val * k.val.val)

private def entire (q : ℂ) (x : ZMod n → ℂ) (i : ZMod n) : ℂ :=
  ∑ k : ZMod n, q^(i.val*k.val) * x k

private def Paired (N : ℕ) [NeZero N] (p q : ℂ) : Prop :=
  ∀ i j : ZMod N, (∑ k : ZMod N, p^(i.val*k.val) * q^(k.val*j.val)) =
    if i = j then (N : ℂ) else 0

private theorem character_zero (hone : (1 : ZMod n).val = 1) (z : ℂ) (hz : z^n = 1) (hn : z ≠ 1) :
    (∑ k : ZMod n, z^k.val) = 0 := by
  have shift (k : ZMod n) : z^(k+1).val = z^k.val * z := by
    rw [ZMod.val_add, hone, ← pow_succ]
    calc
      _ = z^((k.val+1)%n + n*((k.val+1)/n)) := by
        rw [pow_add, pow_mul, hz, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  have e : (∑ k : ZMod n, z^k.val) * z = ∑ k : ZMod n, z^k.val := by
    rw [Finset.sum_mul]
    simp only [← shift]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun k => z^k.val)
  have h : (∑ k : ZMod n, z^k.val) * (z-1) = 0 := by
    rw [mul_sub, e, mul_one, sub_self]
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn)

private theorem paired_root (hone : (1 : ZMod n).val = 1)
    {q : ℂ} (hq : IsPrimitiveRoot q n) : Paired n (conj q) q := by
  have hc : conj q * q = 1 := by
    rw [Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one hq.pow_eq_one (NeZero.ne n)]
    norm_num
  have hc' (m : ℕ) : (conj q)^m * q^m = 1 := by rw [← mul_pow, hc, one_pow]
  intro i j
  let z := (conj q)^i.val * q^j.val
  have he : (∑ k : ZMod n, (conj q)^(i.val*k.val) * q^(k.val*j.val)) =
      ∑ k : ZMod n, z^k.val := by
    refine Finset.sum_congr rfl ?_
    intro k _
    dsimp [z]
    rw [Nat.mul_comm k.val j.val, pow_mul, pow_mul, mul_pow]
  rw [he]
  by_cases hij : i = j
  · have h1 : z = 1 := by dsimp [z]; rw [hij, hc']
    simp [hij, h1, ZMod.card]
  rw [ite_eq_right hij]
  apply character_zero hone
  · have hp : (conj q)^n = 1 := by rw [← map_pow, hq.pow_eq_one, map_one]
    dsimp [z]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i.val n,
      Nat.mul_comm j.val n, pow_mul, pow_mul, hp, hq.pow_eq_one, one_pow, one_pow, one_mul]
  · intro hz
    have hex : q^i.val = q^j.val := by
      calc
        _ = z * q^i.val := by rw [hz, one_mul]
        _ = ((conj q)^i.val * q^i.val) * q^j.val := by dsimp [z]; ring
        _ = _ := by rw [hc', one_mul]
    exact hij (ZMod.val_injective n (hq.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) hex))

private theorem paired_flip {p q : ℂ} (h : Paired n p q) : Paired n q p := by
  intro i j
  calc
    _ = ∑ k : ZMod n, p^(j.val*k.val) * q^(k.val*i.val) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [Nat.mul_comm i.val k.val, Nat.mul_comm k.val j.val]
      exact mul_comm _ _
    _ = _ := by rw [h j i]; simp only [eq_comm]

private theorem inverse_full {p q : ℂ} (h : Paired n p q) (x : ZMod n → ℂ) (i : ZMod n) :
    entire p (entire q x) i = (n : ℂ) * x i := by
  simp only [entire, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  unfold Paired at h
  simp only [← Finset.sum_mul, h]
  simp [ite_mul]

private def pad (U : Finset (ZMod n)) (x : ↥U → ℂ) (i : ZMod n) : ℂ :=
  if hi : i ∈ U then x ⟨i,hi⟩ else 0

private theorem restrict_row (q : ℂ) (B U : Finset (ZMod n)) (x : ↥U → ℂ) (i : ↥B) :
    (physical q B U).mulVecLin x i = entire q (pad U x) i.val := by
  let f (k : ZMod n) : ℂ := q^(i.val.val * k.val) * pad U x k
  have cut : (∑ k ∈ U, f k) = ∑ k : ZMod n, f k :=
    Finset.sum_subset (Finset.subset_univ U) (by
      intro k _ hk
      simp [f, pad, hk])
  refine Eq.trans ?_ cut
  rw [Matrix.mulVecLin_apply, Finset.sum_subtype U (p := fun i => i ∈ U)
    (fun _ => Iff.rfl) f]
  change (∑ k : ↥U, q^(i.val.val*k.val.val) * x k) = _
  refine Finset.sum_congr rfl ?_
  intro k _
  simp [f, pad, k.property]

private abbrev Null (q : ℂ) (B U : Finset (ZMod n)) :=
  ↥(LinearMap.ker (physical q B U).mulVecLin)

private theorem repad {q : ℂ} {B U D : Finset (ZMod n)} (hd : D = Bᶜ) (x : Null q B U) :
    pad D (fun i => entire q (pad U x.val) i.val) = entire q (pad U x.val) := by
  subst D
  funext i
  by_cases hi : i ∈ B
  · have hz := congrFun (LinearMap.mem_ker.mp x.property) (⟨i,hi⟩ : ↥B)
    rw [restrict_row] at hz
    have hi' : entire q (pad U x.val) i = 0 := hz
    simp [pad, hi, hi']
  · simp [pad, hi]

private def jump {p q : ℂ} (h : Paired n p q) (B U C D : Finset (ZMod n))
    (hc : C = Uᶜ) (hd : D = Bᶜ) : Null q B U →ₗ[ℂ] Null p C D where
  toFun x := ⟨fun i => entire q (pad U x.val) i.val, by
    apply LinearMap.mem_ker.mpr
    funext i
    rw [restrict_row, repad hd x, inverse_full h]
    have hi : i.val ∉ U := Finset.mem_compl.mp (by rw [← hc]; exact i.property)
    simp [pad, hi]⟩
  map_add' x y := by
    apply Subtype.ext
    funext i
    change entire q (pad U (x.val + y.val)) i.val =
      entire q (pad U x.val) i.val + entire q (pad U y.val) i.val
    unfold entire
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    by_cases hk : k ∈ U <;> simp [pad, hk, mul_add]
  map_smul' a x := by
    apply Subtype.ext
    funext i
    change entire q (pad U (a • x.val)) i.val = a * entire q (pad U x.val) i.val
    unfold entire
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    by_cases hk : k ∈ U <;> simp [pad, hk]; ring

private theorem double_jump {p q : ℂ} (h : Paired n p q) (B U C D : Finset (ZMod n))
    (hc : C = Uᶜ) (hd : D = Bᶜ) (hb : B = Dᶜ) (hu : U = Cᶜ) (x : Null q B U) :
    jump (paired_flip h) C D B U hb hu (jump h B U C D hc hd x) = (n : ℂ) • x := by
  apply Subtype.ext
  funext i
  change entire p (pad D (fun j => entire q (pad U x.val) j.val)) i.val = (n : ℂ) * x.val i
  rw [repad hd x, inverse_full h]
  simp [pad, i.property]

/-- Complex-linear on the coefficients: only the *matrix* uses conj q. -/
private def exchange {p q : ℂ} (h : Paired n p q) (B U : Finset (ZMod n)) :
    Null q B U ≃ₗ[ℂ] Null p Uᶜ Bᶜ := by
  let f := jump h B U Uᶜ Bᶜ rfl rfl
  let g := jump (paired_flip h) Uᶜ Bᶜ B U (by simp) (by simp)
  have gf (x : Null q B U) : g (f x) = (n : ℂ) • x :=
    double_jump h B U Uᶜ Bᶜ rfl rfl (by simp) (by simp) x
  have fg (y : Null p Uᶜ Bᶜ) : f (g y) = (n : ℂ) • y :=
    double_jump (paired_flip h) Uᶜ Bᶜ B U (by simp) (by simp) rfl rfl y
  exact {
    toFun := f
    map_add' := by intro x y; exact map_add f x y
    map_smul' := by intro a x; exact map_smul f a x
    invFun := fun y => (n : ℂ)⁻¹ • g y
    left_inv := by
      intro x
      change (n : ℂ)⁻¹ • g (f x) = x
      rw [gf, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (NeZero.ne n) : (n : ℂ) ≠ 0), one_smul]
    right_inv := by
      intro y
      change f ((n : ℂ)⁻¹ • g y) = y
      rw [map_smul, fg, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast (NeZero.ne n) : (n : ℂ) ≠ 0), one_smul] }

private theorem nullity (q : ℂ) (B U : Finset (ZMod n)) :
    Module.finrank ℂ (Null q B U) = U.card - (physical q B U).rank := by
  let M := physical q B U
  have hr : M.rank = Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
    have eq : Matrix.toLin (Pi.basisFun ℂ ↥U) (Pi.basisFun ℂ ↥B) M = M.mulVecLin := by
      rw [Matrix.toLin_eq_toLin']
      apply LinearMap.ext
      intro v
      rfl
    rw [← eq]
    exact M.rank_eq_finrank_range_toLin _ _
  have d := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [← hr, Module.finrank_pi, Fintype.card_coe] at d
  change Module.finrank ℂ (LinearMap.ker M.mulVecLin) = U.card - M.rank
  omega

/-- q itself, not a transformed pair or the inverse root, occurs on both sides. -/
theorem kernel_exchange (hone : (1 : ZMod n).val = 1) {q : ℂ}
    (hq : IsPrimitiveRoot q n) : ∀ B U : Finset (ZMod n),
    U.card - (physical q B U).rank =
      (Bᶜ : Finset (ZMod n)).card - (physical q Uᶜ Bᶜ).rank := by
  intro B U
  let : StarOrderedRing ℂ := RCLike.toStarOrderedRing (K := ℂ)
  have er : physical (conj q) Uᶜ Bᶜ = ((physical q Uᶜ Bᶜ)ᵀ)ᴴ := by
    ext i k
    change (conj q)^(i.val.val*k.val.val) = conj (q^(i.val.val*k.val.val))
    rw [map_pow]
  have d := (exchange (paired_root hone hq) B U).finrank_eq
  rw [nullity, nullity, er, Matrix.rank_conjTranspose, Matrix.rank_transpose] at d
  exact d

theorem kernel_exchange14 {q : ℂ} (hq : IsPrimitiveRoot q 14)
    (B U : Finset (ZMod 14)) :
    U.card - (physical q B U).rank =
      (Bᶜ : Finset (ZMod 14)).card - (physical q Uᶜ Bᶜ).rank :=
  kernel_exchange (by decide) hq B U

end RF.T41.Cyclic
