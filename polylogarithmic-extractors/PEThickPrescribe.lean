module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PEThickPolar
import Mathlib.FieldTheory.Finiteness

public section
noncomputable section

/-! # Translation of a tuple of quadratic maps -/

section

open Classical

namespace PolylogExtractors.Thick

open Finset Compression Tower

variable {X Y : Type}
  {μ : X → ℝ} {ν : Y → ℝ} {r l p n d s t h ℓ j R q a T : ℕ}

/-- The product-side labels for the slope decomposition. -/
@[expose] def packed {m : ℕ} (f : Marks r → X → Word m) (x : X) : Word (width r m) :=
  Replace.batch fun k => f k x

variable {i : ℕ}
  {f : Marks r → X → Word (deg i+deg i)} {g : Marks r → Y → Word (deg i+deg i)}

/-- Compress each sum of two projected words. -/
@[expose] def products (i l : ℕ)
    (f : Marks r → X → Word (deg i+deg i)) (g : Marks r → Y → Word (deg i+deg i)) :=
  Replace.table (fun _ => compress i l) f g

/-- Translation changes the cross term of a binary quadratic only by separate functions. -/
private theorem shift (c x y : Word (deg i+deg i)) :
    compress i l (c+x+y) =
      compress i l (c+x) + (compress i l y + Compression.polar i l c y) +
        Compression.polar i l x y := by
  have q := Compression.more i l
  rw [q.expansion (c+x), q.left]
  simp only [add_assoc]

private theorem batch_shift
    (c x y : Word (width r (deg i+deg i))) :
    Replace.batch (fun k : Marks r => compress i l (Replace.block k c +
      Replace.block k x + Replace.block k y)) =
    Replace.batch (fun k : Marks r => compress i l (Replace.block k c + Replace.block k x))
    + Replace.batch (fun k : Marks r => compress i l (Replace.block k y) +
        Compression.polar i l (Replace.block k c) (Replace.block k y))
    + Replace.batch (fun k : Marks r => Compression.polar i l (Replace.block k x)
        (Replace.block k y)) := by
  simp only [shift]
  rfl

/-- The two translations and the two pure terms are absorbed by weights. -/
theorem chart {L : Word s →ₗ[ZMod 2] Word (width r (deg i+deg i))}
    {R : Word t →ₗ[ZMod 2] Word (width r (deg i+deg i))}
    {u v : Word (width r (deg i+deg i))}
    {a : X → Word s} {b : Y → Word t}
    (hf : ∀ x, 0 < μ x → packed f x = u + L (a x))
    (hg : ∀ y, 0 < ν y → packed g y = v + R (b y)) :
    Chart μ ν a b (products i l f g) (cross i l r L R) := by
  intro ξ
  let c := u+v
  let left (x : X) := Replace.batch fun k : Marks r =>
    compress i l (Replace.block k c + Replace.block k (L (a x)))
  let right (y : Y) := Replace.batch fun k : Marks r =>
    compress i l (Replace.block k (R (b y))) +
      Compression.polar i l (Replace.block k c) (Replace.block k (R (b y)))
  refine ⟨fun x => phase (left x) ξ,fun y => phase (right y) ξ,
    fun x => (Fourier.abs_phase _ _).le,fun y => (Fourier.abs_phase _ _).le,?_⟩
  intro x y hx hy
  let mid := Replace.batch fun k : Marks r =>
    Compression.polar i l (Replace.block k (L (a x))) (Replace.block k (R (b y)))
  have eq : products i l f g x y = left x + right y + mid := by
    refine Eq.trans ?_ (batch_shift (l := l) c (L (a x)) (R (b y)))
    unfold products Replace.table
    apply congrArg Replace.batch
    funext k
    apply congrArg (compress i l)
    rw [show f k x = Replace.block k (packed f x) by simp [packed],
        show g k y = Replace.block k (packed g y) by simp [packed],hf x hx,hg y hy]
    rw [Replace.block_add, Replace.block_add]
    unfold c
    rw [Replace.block_add]
    ac_rfl
  rw [Fourier.swap,eq,Fourier.add,Fourier.add,cross_apply]
  rfl

end PolylogExtractors.Thick

end

/-! ## Slope pieces with a large first projection -/

section

open Classical

namespace PolylogExtractors.Thick

open Finset Compression Boxes
open Module (finrank)

variable {X Y : Type} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
  {r m T k h b n : ℕ} {δ : ℝ} {f : Marks r → X → Word m}

/-- A slope piece where the first coordinate is still large. -/
@[expose] def Retains (p : X → ℝ) (f : Marks r → X → Word m) (T k : ℕ) :=
  Source p 0 ∧ ∃ (s : ℕ) (_ : s ≤ width r m) (L : Word s →ₗ[ZMod 2] Word (width r m))
      (c : Word (width r m)) (a : X → Word s),
    (∀ x, 0 < p x → packed f x = c + L (a x)) ∧ Spread p a (1/(20*(T:ℝ))) ∧
      k ≤ finrank (ZMod 2) (LinearMap.range ((original r m).comp L))

omit [Fintype X] in
private theorem count_range {s j : ℕ} {u : Finset X} (L : Word s →ₗ[ZMod 2] Word m)
    (f : X → Word m) (c : Word m) (h : 2^j ≤ (u.image f).card)
    (hL : ∀ x ∈ u, ∃ t, f x = c + L t) :
    j ≤ finrank (ZMod 2) (LinearMap.range L) := by
  let V := LinearMap.range L
  have hv (z : u.image f) : z.val - c ∈ V := by
    obtain ⟨y,hy,hyz⟩ := mem_image.mp z.property
    obtain ⟨t,ht⟩ := hL y hy
    exact ⟨t,by rw [← hyz, ht, add_sub_cancel_left]⟩
  let e : u.image f → V := fun z => ⟨z.val - c, hv z⟩
  have he : Function.Injective e := fun x y heq =>
    Subtype.ext (sub_left_inj.mp (show x.val-c = y.val-c from congrArg Subtype.val heq))
  have hcard := Fintype.card_le_of_injective ((Module.finBasis (ZMod 2) V).equivFun ∘ e)
    ((Module.finBasis (ZMod 2) V).equivFun.injective.comp he)
  have hl : 2^j ≤ 2^finrank (ZMod 2) V :=
    h.trans (by rw [Fintype.card_coe] at hcard; simpa [ZMod.card] using hcard)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hl

private theorem mass_floor {h m r T : ℕ} (hr : r+1 ≤ T) :
    1/(2:ℝ)^(h + (m / 20 + 1)) ≤
      (2:ℝ)^(-(1/(20*(T:ℝ))*width r m)) * (1/2^h) := by
  have ht : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have le : (1/(20*(T:ℝ)))*(width r m:ℝ) ≤ ((m/20+1:ℕ):ℝ) := by
    rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < 20*(T:ℝ))]
    exact_mod_cast (show width r m ≤ 20*T*(m/20+1) by
      unfold width
      rw [Compression.count]
      have hh : m ≤ 20*(m/20+1) := by omega
      refine (Nat.mul_le_mul hr hh).trans_eq ?_
      ac_rfl)
  rw [one_div,one_div ((2:ℝ)^h),← Real.rpow_natCast,← Real.rpow_natCast (2:ℝ) h,
    ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  rw [Nat.cast_add]
  linarith

/-- Peel a single input until little unnormalized mass remains.
Only an upper bound is used for the integrand on the discarded part. -/
theorem peel (p : ∀ x, 0 ≤ μ x) (hr : r+1 ≤ T) (hb : h + (m/20+1) + k ≤ b)
    {s : Finset X} (light : Replace.Light μ s (f none) b)
    (d : 0 ≤ δ) (g : X → ℝ) (top : ∀ x, g x ≤ 1)
    (test : ∀ P, Retains P f T k → ∑ x, P x * g x ≤ δ) :
    (∑ x ∈ s, μ x * g x) ≤ wt μ s * δ + 1/2^h := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : wt μ s ≤ 1/(2:ℝ)^h
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (nn p s) d))
      exact le_trans (sum_le_sum fun x _ => mul_le_of_le_one_right (p x) (top x)) hs
    have hs' := lt_of_not_ge hs
    have ht : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
    obtain ⟨u,sub,hl,z,hz,L,_,c,a,eq,spread⟩ :=
      piece (packed f) le_rfl (by positivity : (0:ℝ) < 1/(20*T)) p
        (lt_trans (by positivity) hs')
    have floor : 1/(2:ℝ)^(h+(m/20+1)) ≤ wt μ u :=
      (mass_floor hr).trans ((mul_le_mul_of_nonneg_left hs'.le (by positivity)).trans hl)
    have pos := lt_of_lt_of_le (by positivity) floor
    have hu : Retains (cond μ u) f T k := by
      refine ⟨is_source p pos,z,hz,L,c,a,?_,spread,?_⟩
      · intro x hx
        refine eq x ?_
        by_contra hn
        simp [Boxes.cond,hn] at hx
      · apply count_range _ (f none) (original r m c) ((light.mono sub).many p floor hb)
        intro x hx
        refine ⟨a x,?_⟩
        have e := congrArg (original r m) (eq x hx)
        rw [map_add] at e
        exact (Replace.block_batch (fun i => f i x) none).symm.trans e
    have paid := test _ hu
    rw [restrict_sum, div_le_iff₀ pos, mul_comm] at paid
    have rest := ih (s \ u) (sdiff_ssubset sub (Replace.nonempty floor))
      (light.mono sdiff_subset)
    rw [← split_wt μ sub,add_mul, add_assoc]
    have e : (∑ x ∈ u, μ x*g x) + ∑ x ∈ s \ u, μ x*g x = ∑ x ∈ s, μ x*g x := by
      rw [add_comm,sum_sdiff sub]
    rw [← e]
    exact add_le_add paid rest

end PolylogExtractors.Thick

end

/-! ## Only the second projected tuple needs slope decomposition -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Thick Boxes Compression
variable {X Y : Type} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
  {r m T k h b n a : ℕ} {δ : ℝ} {f : X → Word m}

theorem peel_right (p : Source μ n) (q : Source ν n) (hr : r+1 ≤ T)
    (ha : h+a ≤ b) (hb : h + (m/20+1) + k ≤ b)
    {s : Finset X} {u : Finset Y} {v : Marks r → Y → Word m}
    (light : Replace.Light μ s f b) (other : Replace.Light ν u (v none) b)
    (d : 0 ≤ δ) (G : X → Y → ℝ) (top : ∀ x y, G x y ≤ 1)
    (test : ∀ P Q, Source P 0 → Source (marginalLaw P f) a → Retains Q v T k →
      ∑ x, ∑ y, P x * Q y * G x y ≤ δ) :
    onBox μ ν (s,u) G ≤ δ + 1/2^h + 1/2^h := by
  let F := fun x => ∑ y ∈ u, ν y * G x y
  have cap (x) : F x ≤ 1 :=
    (sum_le_sum fun y _ => mul_le_of_le_one_right (q.1 y) (top x y)).trans (Replace.at_most q u)
  have box : onBox μ ν (s,u) G = ∑ x ∈ s, μ x * F x := by
    simp only [onBox,F,mul_sum,mul_assoc]
  rw [box]
  by_cases hs : wt μ s ≤ 1/(2:ℝ)^h
  · exact (sum_le_sum fun x _ => mul_le_of_le_one_right (p.1 x) (cap x)).trans
      (hs.trans (le_add_of_nonneg_left (by positivity)))
  have pos : 0 < wt μ s := lt_trans (by positivity) (lt_of_not_ge hs)
  let P := Boxes.cond μ s
  have hP : Source P 0 := is_source p.1 pos
  have atoms := Folded.label_source p (le_of_not_ge hs) light ha
  have cap' (y) : (∑ x, P x * G x y) ≤ 1 :=
    (sum_le_sum fun x _ => mul_le_of_le_one_right (hP.1 x) (top x y)).trans_eq hP.2.1
  have z := peel q.1 hr hb other d _ cap' (by
    intro Q hQ
    simp only [mul_sum]
    rw [sum_comm]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using test P Q hP atoms hQ)
  have step : (∑ x, P x * F x) ≤ δ + 1/2^h := by
    refine le_trans (le_of_eq ?_) (z.trans (add_le_add
      (mul_le_of_le_one_left d (Replace.at_most q u)) le_rfl))
    simp only [F,mul_sum]
    rw [sum_comm]
    simp only [mul_assoc,mul_comm]
  rw [show P = Boxes.cond μ s from rfl,restrict_sum,div_le_iff₀ pos] at step
  exact step.trans ((mul_le_of_le_one_right (by positivity) (Replace.at_most p s)).trans
    (le_add_of_nonneg_right (by positivity)))

end PolylogExtractors.Vary

end

/-! ## Atom and slope bounds for cosets of a prescribed codimension -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Module (finrank)
local notation "𝔽" => ZMod 2
variable {X : Type} [Fintype X] {μ : X → ℝ} {s k g b : ℕ} {a : X → Word s}

/-- The affine and arbitrary first-side laws will both give this estimate. -/
@[expose] def Cosets (μ : X → ℝ) (a : X → Word s) (k g : ℕ) :=
  ∀ H : Submodule 𝔽 (Word s), k + finrank 𝔽 H ≤ s → ∀ w,
    (∑ x, if a x - w ∈ H then μ x else 0) ≤ 1/(2:ℝ)^g

theorem cosets_of_atoms (hμ : Source μ 0) (ha : Source (marginalLaw μ a) b)
    (cost : s+g ≤ k+b) : Cosets μ a k g := by
  intro H hs w
  let L := univ.image fun v : H => v.val + w
  have card : L.card ≤ 2^(finrank 𝔽 H) := by
    refine card_image_le.trans_eq ?_
    rw [card_univ, Module.card_eq_pow_finrank (K := 𝔽), ZMod.card]
  rw [← sum_filter]
  apply (mass_on hμ.1 ha.2.2 L ?_).trans
  · rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine (mul_le_mul_of_nonneg_right (show (L.card:ℝ) ≤ 2^finrank 𝔽 H by exact_mod_cast card)
      (by positivity : (0:ℝ) ≤ 2^g)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  · intro x hx
    exact mem_image.mpr ⟨⟨a x-w,(mem_filter.mp hx).2⟩,mem_univ _,sub_add_cancel _ _⟩

end PolylogExtractors.Vary

end

/-! ## Each row-label fiber on the support lies in a coset of the kernel -/

section

open Classical Finset
namespace PolylogExtractors.Vary

local notation "𝔽" => ZMod 2
variable {X : Type} [Fintype X] {μ : X → ℝ} {s t k g : ℕ} {a : X → Word s}

theorem fiber (hμ : Source μ 0) (ha : Cosets μ a k g)
    (D : Word s →ₗ[𝔽] Word t →ₗ[𝔽] 𝔽) (hr : k ≤ Thick.rank D) (f : X → Word t)
    (eq : ∀ x y, 0 < μ x → 0 < μ y → f x = f y → D (a x) = D (a y)) (z : Word t) :
    marginalLaw μ f z ≤ 1/(2:ℝ)^g := by
  by_cases hit : ∃ x, 0 < μ x ∧ f x = z
  · obtain ⟨y,hy,rfl⟩ := hit
    have hk := D.finrank_range_add_finrank_ker
    rw [show Module.finrank 𝔽 (Word s) = s by simp [Word]] at hk
    refine le_trans ?_ (ha (LinearMap.ker D) ((Nat.add_le_add_right hr _).trans_eq hk) (a y))
    refine sum_le_sum fun x _ => ?_
    rcases (hμ.1 x).eq_or_lt with hx|hx
    · simp [← hx]
    by_cases he : f x = f y
    · have ker : a x-a y ∈ LinearMap.ker D :=
        LinearMap.mem_ker.mpr (by rw [map_sub,eq x y hx hy he,sub_self])
      simp [ker,he]
    rw [ite_eq_right he]
    split <;> first | exact hx.le | exact le_rfl
  have zero : marginalLaw μ f z = 0 := by
    refine sum_eq_zero fun x _ => ?_
    rcases (hμ.1 x).eq_or_lt with hx|hx
    · simp [← hx]
    exact ite_eq_right (fun e => hit ⟨x,hx,e⟩)
  rw [zero]
  positivity

end PolylogExtractors.Vary

end

/-! ## Restricting only the distinguished block of the first tuple -/

section

open Classical
namespace PolylogExtractors.Vary

open Thick Tower Compression
local notation "𝔽" => ZMod 2
variable {X : Type} {s m r l i t : ℕ}

/-- For a frequency supported on block zero the other blocks can be filled
arbitrarily. We fill them all by the same value. -/
@[expose] def copies (r : ℕ) (P : Word s →ₗ[𝔽] Word m) : Word s →ₗ[𝔽] Word (width r m) where
  toFun x := Replace.batch (fun _ : Marks r => P x)
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

theorem copy_original (r : ℕ) (P : Word s →ₗ[𝔽] Word m) :
    (original r m).comp (copies r P) = P := by
  refine LinearMap.ext fun x => ?_
  exact Replace.block_batch (fun _ : Marks r => P x) none

variable {f : Marks r → X → Word (deg i+deg i)}
  {P : Word s →ₗ[𝔽] Word (deg i+deg i)}
  (R : Word t →ₗ[𝔽] Word (width r (deg i+deg i)))

/-- The translated original projection and the arbitrary other entries
give the same equality test as the linear part on block zero. -/
theorem same_label (ξ : Word l) (x y : X) {c : Word (deg i+deg i)} {u v : Word s}
    (hx : f none x = c + P u) (hy : f none y = c + P v)
    (he : row (packed f) (cross i l r LinearMap.id R) x (Flat.transpose (original r l) ξ) =
      row (packed f) (cross i l r LinearMap.id R) y (Flat.transpose (original r l) ξ)) :
    cross i l r (copies r P) R (Flat.transpose (original r l) ξ) u =
      cross i l r (copies r P) R (Flat.transpose (original r l) ξ) v := by
  let z := Flat.transpose (original r l) ξ
  have h : cross i l r LinearMap.id R z (packed f x) =
      cross i l r LinearMap.id R z (packed f y) := by
    change Flat.coords (cross i l r LinearMap.id R z (packed f x)) =
      Flat.coords (cross i l r LinearMap.id R z (packed f y)) at he
    simpa only [Flat.linear_coords] using congrArg Flat.linear he
  have orig (x : X) : original r (deg i+deg i) (packed f x) = f none x :=
    Replace.block_batch (fun j => f j x) none
  have orig' (w : Word s) : original r (deg i+deg i) (copies r P w) = P w :=
    DFunLike.congr_fun (copy_original r P) w
  refine LinearMap.ext fun w => ?_
  have hw := DFunLike.congr_fun h w
  simp only [z,cross_original,LinearMap.id_apply,orig,hx,hy,(Compression.more i l).left,
    Pivot.add,add_right_inj] at hw
  rw [cross_original,cross_original,orig',orig']
  exact hw

end PolylogExtractors.Vary

end

/-! ## Prescribing the two contributions to each advice word -/

section

namespace PolylogExtractors.Thick
open Compression Finset Tower

variable {r n p l d : ℕ}

/-- Competitors may agree with each other, but must differ from the distinguished word. -/
@[expose] def separate (A : Bundle r p) : Prop :=
  ∀ i, A (some i) ≠ A none

end PolylogExtractors.Thick

end
