module

public import PEExactGridCosts
import PEArcProof
import PEProofs

public section
noncomputable section

/-! # Orthogonality of the columns of a random table -/

section

namespace PolylogExtractors.Exercise.Table
open Finset Classical

variable {m : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

theorem columns {ξ : Word m} (h : ξ ≠ 0) (y z : Y) :
    avg (fun x : Y → Word m => phase ξ (x y) * phase ξ (x z)) =
      if y = z then 1 else 0 := by
  by_cases e : y = z
  · simp [e, Fourier.self, Avg.const]
  simp only [e, ↓reduceIte]
  obtain ⟨b,hb⟩ : ∃ b, phase ξ b = -1 := by
    by_contra! h'
    have hc : ∀ b, phase ξ b = 1 := fun b => (Fourier.signs ξ b).resolve_right (h' b)
    have ha := Fourier.sum_word ξ
    simp [hc, h] at ha
  let d : Y → Word m := fun t => if t = y then b else 0
  let f : (Y → Word m) → ℝ := fun x => phase ξ (x y) * phase ξ (x z)
  have hs := Avg.reindex (Equiv.addRight d) f
  have hn : (fun x => f (Equiv.addRight d x)) = fun x => (-1:ℝ) * f x := by
    funext x
    simp [f, d, Ne.symm e, Fourier.sum_input ξ (x y) b, hb]
  rw [hn, Avg.cmul] at hs
  change avg f = 0
  linarith

theorem moment {ξ : Word m} (h : ξ ≠ 0) (v : Y → ℝ) :
    avg (fun x : Y → Word m => (∑ y, v y * phase ξ (x y)) ^ 2) = ∑ y, v y ^ 2 := by
  have e (x : Y → Word m) :
      (∑ y, v y * phase ξ (x y)) ^ 2 =
        ∑ y, ∑ z, (v y*v z)*(phase ξ (x y)*phase ξ (x z)) := by
    rw [sq, sum_mul]
    exact sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
  simp_rw [e, Avg.sum, Avg.cmul, columns h]
  simp [mul_ite, sq]

end PolylogExtractors.Exercise.Table

end

/-! ## Uniform joint law with genuine cancellation in each nonzero frequency -/

section

namespace PolylogExtractors.Exercise.Table
open Finset Classical

/-- Tables of `m`-bit words indexed by `2h`-bit addresses. -/
abbrev Rows (m h : ℕ) := Word (2*h) → Word m

/-- Joint law of a uniform table and an independent uniform address. -/
@[expose] def law {m h : ℕ} (x : Rows m h) (y : Word (2*h)) := flat univ x * fair (2*h) y

variable {m h : ℕ}

theorem cap {r : ℝ} (hr : |r| ≤ 1) : r^2 ≤ 1 := by
  simpa using pow_le_pow_left₀ (abs_nonneg r) hr 2

theorem test {ξ : Word m} (e : ξ ≠ 0) (u : Rows m h → ℝ) (v : Word (2*h) → ℝ)
    (hu : Weight u) (hv : Weight v) :
    |avg (fun x => u x * ∑ y, v y * phase ξ (x y))| ≤ (2:ℝ)^h := by
  let R := fun x : Rows m h => ∑ y, v y * phase ξ (x y)
  have hsq : (avg fun x => u x * R x)^2 ≤ ((2:ℝ)^h)^2 := by
    calc
      _ ≤ avg fun x => (u x * R x)^2 := Avg.square _
      _ ≤ avg fun x => R x ^ 2 := Avg.mono fun x => by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (cap (hu x))
      _ = ∑ y, v y ^ 2 := moment e v
      _ ≤ ∑ _ : Word (2*h), (1:ℝ) := sum_le_sum fun y _ => cap (hv y)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one, TV.card_real,
                       ← pow_mul, Nat.mul_comm h]
  exact abs_le_of_sq_le_sq hsq (by positivity)

theorem exclusion (m h : ℕ) :
    Comparison.Excludes (fun _ : Rows m h => {0}) h law (fun x y => x y) := by
  intro ξ u v hu hv
  by_cases e : ξ = 0
  · simp [e]
  have b := test e u v hu hv
  simp only [mem_singleton, e, ↓reduceIte]
  have a (x : Rows m h) (y : Word (2*h)) :
      law x y * u x * v y * phase ξ (x y) =
        flat univ x * (u x * (v y * phase ξ (x y))) / (2:ℝ)^(2*h) := by
    rw [law,fair]
    ring
  simp_rw [a, ← sum_div, ← mul_sum, flat_avg, abs_div, abs_of_pos
    (pow_pos (by norm_num : (0:ℝ)<2) (2*h))]
  rw [show (2:ℝ)^(2*h) = 2^h * 2^h by rw [two_mul,pow_add], ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr b) (by positivity)

end PolylogExtractors.Exercise.Table

end

/-! ## The table read, its two distinct names and a centered equality test -/

section

namespace PolylogExtractors.Exercise.Table
open Finset Classical

open Comparison Thick Compression

theorem gap (r l J : ℕ) : Gap r l J {0} := by
  refine ⟨mem_singleton_self 0, ?_⟩
  intro ξ hξ v e
  have hs : Function.Surjective (original r l) := by
    intro x
    exact ⟨Replace.batch fun _ : Marks r => x, Replace.block_batch (fun _ : Marks r => x) none⟩
  have h₁ : Function.LeftInverse Flat.coords (Flat.linear (n := l)) := Flat.coords_linear
  have h₂ : Function.LeftInverse Flat.linear (Flat.coords (n := width r l)) := Flat.linear_coords
  have hi : Function.Injective (Flat.transpose (original r l)) :=
    h₂.injective.comp ((LinearMap.dualMap_injective_of_surjective hs).comp h₁.injective)
  apply hi
  rw [map_zero, ← e]
  exact sum_eq_zero fun i _ => mem_singleton.mp (hξ i)

/-- Give the original block the zero label and its rival the all-ones label. -/
@[expose] def label (p : ℕ) (i : Marks 1) : Word p := if i = none then 0 else 1

/-- Evaluate the chosen block with its prefix and label as advice. -/
@[expose] def ask {l : ℕ} (p : ℕ) (G : Word l → Word (p+p) → Word 1)
    (w : Word (width 1 l)) (i : Marks 1) :=
  G (Replace.block i w) (Fin.append (prefixes p (fun j => Replace.block j w) i) (label p i))

theorem apart {p : ℕ} (hp : 0 < p) (v w : Word p) (i : Fin 1) :
    Fin.append v (label p (some i)) ≠ Fin.append w (label p none) := by
  intro e
  have a := congrFun (Net.joined e).2 ⟨0,hp⟩
  simp [label] at a

/-- Score agreement of the two bits by one and disagreement by minus one. -/
@[expose] def compareBit (x y : Word 1) : ℝ := if x = y then 1 else -1

theorem centered (y : Word 1) : ∑ x, compareBit x y = 0 := by
  have e (x : Word 1) : compareBit x y = (if x = y then 2 else 0) - 1 := by
    unfold compareBit
    split <;> norm_num
  simp_rw [e]
  rw [sum_sub_distrib,sum_ite_eq',sum_const,card_univ,nsmul_eq_mul,TV.card_real]
  norm_num

end PolylogExtractors.Exercise.Table

end

/-! ## Comparison of two answers selected from one table column -/

section

namespace PolylogExtractors.Exercise.Table
open Finset Classical

open Comparison Thick Compression

theorem mass (m h : ℕ) : (∑ x : Rows m h, ∑ y, law x y) = 1 := by
  have a : (2:ℕ)^0 ≤ (univ : Finset (Rows m h)).card := by
    rw [pow_zero,card_univ]
    exact Fintype.card_pos
  simp only [law, ← mul_sum, Net.Board.fair_sum, mul_one, (from_flat a).2.1]

/-- Bound the absolute correlation of the answers over a uniform table and an independent uniform
address. -/
@[expose] def Honest (p l h : ℕ) (G : Word l → Word (p+p) → Word 1) : Prop :=
  |∑ x : Rows (width 1 l) h, ∑ y, law x y *
    compareBit (ask p G (x y) none) (ask p G (x y) (some 0))| ≤
      1/(2:ℝ)^(100*p) + 1/(2:ℝ)^((h:ℝ)/3)

theorem honest {p l h J : ℕ} {G : Word l → Word (p+p) → Word 1}
    (hp : 0 < p) (c : Controls 1 l p 1 h J G) : Honest p l h G := by
  let U := fun (x : Rows (width 1 l) h) y (i : Marks 1) => Replace.block i (x y)
  have ex : Excludes (fun _ => {0}) h law (fun x y => Replace.batch (U x y)) := by
    simp only [U, Vary.restore]
    exact exclusion _ _
  have a (x : Rows (width 1 l) h) (y : Word (2*h)) : |law x y| ≤ law x y := by
    simp only [law, flat, mem_univ, ↓reduceIte, fair]
    exact (abs_of_nonneg (by positivity)).le
  have b (x y : Word 1) : |compareBit x y| ≤ 1 := by
    unfold compareBit
    split <;> norm_num
  have d := c _ _ law law U (fun _ => {0}) a (mass _ _).le ex ex (fun _ _ _ => gap _ _ _)
    (fun _ _ _ => 0) (fun _ i _ => label p i) (fun _ z t => compareBit z (t 0))
    (fun _ _ _ => b _ _) (fun _ _ => centered _)
  dsimp only [named] at d
  have diff (x y) : ∀ i : Fin 1,
      Fin.append (prefixes p (U x y) (some i)) (label p (some i)) ≠
        Fin.append (prefixes p (U x y) none) (label p none) :=
    fun i => apart hp _ _ i
  simp only [zero_add, mass] at d
  unfold Honest
  refine le_trans (le_of_eq (congrArg abs ?_)) d
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [ite_eq_left (diff x y)]
  rfl

end PolylogExtractors.Exercise.Table

end

/-! ## A simultaneous family of nonzero-length weighted comparisons -/

section

namespace PolylogExtractors.Exercise.Table
open Finset Classical

theorem advice_applied : ∃ C : ℕ, 1 ≤ C ∧ (∀ p : ℕ, 1 ≤ p → scale 64 ≤ p →
    ∃ l h J : ℕ, p ≤ l ∧ l ≤ C*p ∧ 200*p ≤ h ∧ h ≤ C*p ∧ 1 ≤ J ∧ J ≤ C ∧
      ∃ G : Word l → Word (p+p) → Word 1, Honest p l h G) := by
  obtain ⟨C,c,l,h,J,b,_,G,t,_⟩ := Verified.advice
  refine ⟨C*2*(Nat.sqrt 2+1), by change 0 < _; positivity, ?_⟩
  intro p hp hp'
  let i : Comparison.Cases := ⟨⟨64,2,p,1,by decide,by decide,hp',le_rfl,hp⟩,show 2 ≤ 64 by decide⟩
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩ := b i
  exact ⟨l i,h i,J i,a₁,a₂,a₃,a₄,a₅,a₆,G i,honest hp (t i 1 le_rfl)⟩

end PolylogExtractors.Exercise.Table

end

/-! ## The generator supplied by the binary field tower -/

section

namespace PolylogExtractors.Exercise
open Classical Finset

open Tower

theorem primitive (i j : ℕ) (hj : 0 < j) (h : j < 3*q i) : alpha i ^ j ≠ 1 := by
  have hp := degree_pos i
  have early (m : ℕ) (b : 0 < m) (c : m < deg i) : alpha i ^ m ≠ 1 := by
    intro e
    let z : Fin (deg i) := ⟨0,hp⟩
    have g := coordinate m c z
    have y := coordinate 0 hp z
    rw [pow_zero,ite_eq_left rfl] at y
    rw [e,y,ite_eq_right b.ne'] at g
    exact one_ne_zero g
  by_cases small : j < deg i
  · exact early j hj small
  intro e
  apply early (3*q i-j) (by omega) (by unfold deg at *;omega)
  have r := torsion i
  rw [← Nat.sub_add_cancel h.le,pow_add,e,mul_one] at r
  exact r

theorem pair (i : ℕ) : slopePair (q i) (alpha (i+2)) 0 1 := by
  have a : 3*q (i+2) = 27*q i := by
    rw [q,q,pow_add]
    omega
  unfold slopePair
  rw [← a]
  exact ⟨torsion _,primitive _,zero_pow (by positivity),one_pow _,zero_ne_one⟩

theorem match_zero {L : Type} [Field L] {Q : ℕ} (hq : 0 < Q) (θ z : L) :
    slopeMember Q θ z 0 := by
  refine ⟨0,fun _ => zero_pow hq.ne',?_⟩
  simp

/-- The identity gives a full zero-slope intersection. -/
theorem axis {L : Type} [Field L] [Fintype L] :
    graphIntersection (AddMonoidHom.id _) (0 : L) 0 = Fintype.card L := by
  let S := {a : L // ∃ b : L, AddMonoidHom.id (L × L) (b,0*b) = (a,0*a)}
  let e : S ≃ L := ⟨Subtype.val,fun a => ⟨a,a,rfl⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Nat.card_congr e).trans Nat.card_eq_fintype_card

end PolylogExtractors.Exercise

end

/-! ## A fractional map with a pole and an attained graph intersection -/

section

namespace PolylogExtractors.Exercise
open Classical Finset

open Tower

/-- First slopes `x` for which `x²/(x²+1)` is defined and belongs to the second family. -/
abbrev curvePoints (Q : ℕ) {L : Type} [Field L] (θ : L) :=
  {x : L // slopeMember Q θ 0 x ∧ x^2 + 1 ≠ 0 ∧ slopeMember Q θ 1 (x^2 / (x^2+1))}

/-- First slopes admitting an identity-map graph intersection larger than `2^(w−1)` with a second
slope. -/
abbrev aligned (Q w : ℕ) {L : Type} [Field L] (θ : L) :=
  {x : L // slopeMember Q θ 0 x ∧ ∃ y, slopeMember Q θ 1 y ∧
    2^(w-1) < graphIntersection (AddMonoidHom.id _) x y}

/-- A slope pair over `Q⁹ = 2^w` elements with `w ≥ 32`, `0 < #curvePoints ≤ 9Q⁶` and `0 <
#aligned ≤ 10Q⁶ < Q⁷`. -/
@[expose] def ArcTrial (n : ℕ) :=
  let v := advicePower (2*scale n)
  let Q := 2^(2*v)
  let w := 9*(2*v)
  ∃ (L : Type) (_ : Field L) (_ : Fintype L) (θ : L),
    Fintype.card L = Q^9 ∧ Fintype.card L = 2^w ∧ 32 ≤ w ∧ slopePair v θ 0 1 ∧
    0 < Nat.card (curvePoints Q θ) ∧ Nat.card (curvePoints Q θ) ≤ 9*Q^6 ∧
    0 < Nat.card (aligned Q w θ) ∧ Nat.card (aligned Q w θ) ≤ 10*Q^6 ∧ 10*Q^6 < Q^7

theorem arc_trial (f : SlopeSeparation) (g : GraphAlignment) (n : ℕ) (hn : 1 ≤ n) :
    ArcTrial n := by
  let i := Nat.clog 3 (8*(2*scale n+1))
  let Q := 2^deg i
  let w := 9*deg i
  let L := K (i+2)
  let θ := alpha (i+2)
  have a : 8*(2*scale n+1) ≤ q i := Nat.le_pow_clog (by decide) _
  have b : 32 ≤ w := by unfold w deg;omega
  have l : Fintype.card L = Q^9 := by
    unfold L Q
    rw [Tower.card,Arc.tower_degree_nine,pow_mul]
  have l' : Fintype.card L = 2^w := by
    unfold L w
    rw [Tower.card,Arc.tower_degree_nine,mul_comm]
  have t : 10 < Q := lt_of_lt_of_le (show 10 < (2:ℕ)^4 by decide)
    (Nat.pow_le_pow_right (by decide) (show 4 ≤ deg i by unfold deg;omega))
  have r := f n (scale n) _ hn le_rfl le_rfl L l θ 0 1 (pair i) 1 1 0 1 1 (by simp)
  have s := g n (scale n) _ hn le_rfl le_rfl w 1 le_rfl b (dvd_refl w)
    L l' θ 0 1 (pair i) (AddMonoidHom.id _)
  have m : slopeMember Q θ 0 0 := match_zero (by omega) _ _
  have m' : slopeMember Q θ 1 0 := match_zero (by omega) _ _
  have u : Nonempty (curvePoints Q θ) := ⟨0,m,by simp,by simpa using m'⟩
  have v : Nonempty (aligned Q w θ) := by
    refine ⟨0,m,0,m',?_⟩
    rw [axis,l']
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨L,inferInstance,inferInstance,θ,l,l',b,pair i,
    Nat.card_pos (α:=curvePoints Q θ),?_,Nat.card_pos (α:=aligned Q w θ),s,?_⟩
  · simpa only [pow_one,one_mul,zero_mul,add_zero] using! r
  change 10*Q^6 < Q^7
  rw [pow_succ' Q 6]
  exact Nat.mul_lt_mul_of_pos_right t (by positivity)

/-- Both counts are positive and strictly smaller than the number Q⁷ of slopes. -/
theorem separation_applied : ∃ n : ℕ, 64 ≤ n ∧ ArcTrial n :=
  ⟨64,le_rfl,arc_trial slopeSeparation graphAlignment 64 (by decide)⟩

end PolylogExtractors.Exercise

end

/-! ## A four-to-one ambient ratio with arbitrarily long directions -/

section

namespace PolylogExtractors.Exercise.Directions
open Module PolylogExtractors.Directions

theorem ratio (A C N : ℕ) :
    ∃ i : DirectionCase A, i.n = 4*i.k ∧ N+1 ≤ i.k ∧
      ∀ m : ℕ, i.n * i.k^C ≤ m*(2*i.n)^C → N+1 ≤ m := by
  let k := (N+1) * 8^(A+C)
  have h : 1 ≤ k := by change 0 < k; unfold k; positivity
  have a : 8^A ≤ k := (Nat.pow_le_pow_right (by decide) (Nat.le_add_right A C)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have b : (N+1)*8^C ≤ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_left C A))
  have t : 2*(4*k) = 8*k := by ring
  have e : (2*(4*k))^A ≤ (4*k)*k^A := by
    rw [t,mul_pow]
    exact Nat.mul_le_mul_right _ (show 8^A ≤ 4*k by omega)
  refine ⟨⟨4*k,k,h,show k ≤ 4*k by omega,e⟩,rfl,
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0 < 8 by decide))).trans b,?_⟩
  intro m d
  change (4*k)*k^C ≤ m*(2*(4*k))^C at d
  rw [t,mul_pow 8 k, ← Nat.mul_assoc m] at d
  have q := Nat.le_of_mul_le_mul_right d (Nat.pow_pos h)
  exact Nat.le_of_mul_le_mul_right (show (N+1)*8^C ≤ m*8^C by omega)
    (Nat.pow_pos (by decide))

end PolylogExtractors.Exercise.Directions

end

/-! ## Periodic vectors in an arbitrary ambient dimension -/

section

namespace PolylogExtractors.Exercise.Directions
open Module

variable (K : Type) [Field K] {k n : ℕ}

/-- Repeat a length-`k` vector periodically to fill `n` coordinates. -/
@[expose] def tile (n : ℕ) (hk : 0 < k) : (Fin k → K) →ₗ[K] (Fin n → K) where
  toFun x i := x ⟨i.val % k, Nat.mod_lt _ hk⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Subspace of length-`n` vectors obtained by repeating a block of length `k`. -/
@[expose] def periodic (n : ℕ) (hk : 0 < k) := LinearMap.range (tile K n hk)

theorem periodic_size (hk : 0 < k) (b : k ≤ n) :
    finrank K (periodic K n hk) = k := by
  have inj : Function.Injective (tile K n hk) := by
    intro x y e
    funext i
    have h : (⟨i.val % k,Nat.mod_lt _ hk⟩ : Fin k) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have w := congrFun e ⟨i.val, lt_of_lt_of_le i.isLt b⟩
    change x ⟨i.val % k,_⟩ = y ⟨i.val % k,_⟩ at w
    rwa [h] at w
  rw [periodic,LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun]

end PolylogExtractors.Exercise.Directions

end
