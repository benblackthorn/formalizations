module

public import PEInitialBase

public section
noncomputable section

/-! # Removing the histories where an exceptional character survives -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)
variable (E : Word w →ₗ[𝔽] Word m)
variable (P : A.Index → Prop) (f : Y → Word m → (Fin r → Word m) → ℝ)

@[expose] def score (ν : X → Y → ℝ) (x : X) (y : Y) :=
  if P (A.log.atPair x y) then
    ν x y * f y (A.result R O E x y none) (fun j => A.result R O E x y (some j))
  else 0

theorem score_price {ν : X → Y → ℝ} (ev : ∀ x y, |ν x y| ≤ μ x y)
    (e : Excludes S h ν U) (J q : ℕ) (hi : Function.Injective (Flat.transpose E))
    (hc : A.room w h) (hm : m ≤ d)
    (hf : ∀ y z b, |f y z b| ≤ 1) (hz : ∀ y b, ∑ z, f y z b = 0) :
    |∑ x, ∑ y, A.score R O E P f ν x y| ≤
      1/(2:ℝ)^(h/2) + mass μ (A.fail R O S J q univ) := by
  refine (mass_score (μ := μ) (f := A.score R O E P f ν)
    (E := fun x y => A.safe R O (S x) J q (A.log.atPair x y) univ) ?_).trans
      (add_le_add (le_trans (le_of_eq ?_)
        (A.terminal_bound R O E P f e J q hi hc hm hf hz)) le_rfl)
  · intro x y
    rw [score]
    split
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hf _ _ _)).trans (ev x y)
    · rw [abs_zero]
      exact (abs_nonneg _).trans (ev x y)
  · apply congrArg abs
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have hm : ((A.last R O).atPair x y).1 = A.log.atPair x y := rfl
    simp only [terminal,hm,A.last_value,result,score]
    by_cases hs : A.safe R O (S x) J q (A.log.atPair x y) univ <;>
      by_cases hP : P (A.log.atPair x y) <;> simp [hs,hP]

end Stage

end PolylogExtractors.Comparison

end

/-! ## The original validity event throughout the iterations -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

@[expose] def reply (E : Word w →ₗ[𝔽] Word m) (t : ℕ)
    (x : X) (y : Y) (j : Marks r) :=
  R.output E t (O j (U x y)) (A.actual x y j)

theorem test {ν : X → Y → ℝ} (ev : ∀ x y, |ν x y| ≤ μ x y)
    (e : Excludes S h ν U) (J q : ℕ) (E : Word w →ₗ[𝔽] Word m)
    (hi : Function.Injective (Flat.transpose E)) (hm : m ≤ d)
    (t : ℕ) (hc : (A.iter R O t).room w h)
    (P : A.Index → Prop) (f : Y → Word m → (Fin r → Word m) → ℝ)
    (hf : ∀ y z b, |f y z b| ≤ 1) (hz : ∀ y b, ∑ z, f y z b = 0) :
    |∑ x, ∑ y, if P (A.log.atPair x y)
      then ν x y * f y (A.reply R O E t x y none)
        (fun j => A.reply R O E t x y (some j)) else 0| ≤
      1/(2:ℝ)^(h/2) + mass μ ((A.iter R O t).fail R O S J q univ) := by
  obtain ⟨Q,hQ⟩ := A.remembered R O P t
  refine le_trans (le_of_eq ?_) ((A.iter R O t).score_price R O E Q f ev e J q hi hc hm hf hz)
  apply congrArg abs
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [score,hQ,result_run,reply]

end Stage

end PolylogExtractors.Comparison

end

/-! ## What remains after any prefix of the iterations -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance

variable (a : AdviceRequest)

theorem advance_le {t : ℕ} (hr : r+1 ≤ a.T) (ht : t ≤ rounds a.T) :
    t*(2*(r+1)*D a) ≤ a.T*(4*b a*D a) := by
  have hb : t ≤ 2*b a := ht.trans (rounds_bound _)
  refine (Nat.mul_le_mul hb (Nat.mul_le_mul_right (D a) (Nat.mul_le_mul_left 2 hr))).trans_eq ?_
  ring

theorem all_room {t : ℕ} (hr : r+1 ≤ a.T) (ht : t ≤ rounds a.T) :
    (r+1)*(v a+2*a.p)+t*(2*(r+1)*D a)+2*(r+1)*w a+D a ≤ bits a/2 := by
  have h := Nat.mul_le_mul_right (v a+2*a.p) hr
  have hp := Nat.mul_le_mul_right (w a) hr
  have hd := (Nat.le_mul_of_pos_left (D a) (by decide : 0 < 80)).trans (read_width a).1
  have hw := Nat.le_mul_of_pos_left (w a) a.hT
  refine le_trans ?_ (large_bits a)
  have hi := advance_le a hr ht
  rw [Nat.mul_add a.T,Nat.mul_add a.T,Nat.mul_add a.T,mul_left_comm a.T 4 (w a),
    mul_left_comm a.T 4 a.p]
  rw [Nat.mul_add a.T,mul_left_comm a.T 2] at h
  rw [mul_assoc 2 (r+1) (w a)]
  omega

theorem all_len {t : ℕ} (hr : r+1 ≤ a.T) (ht : t ≤ rounds a.T) :
    (r+1)*v a+t*(2*(r+1)*D a)+2*(r+1)*w a ≤ len a/16 := by
  refine le_trans ?_ (row_length a)
  rw [Nat.mul_add a.T,Nat.mul_add a.T,mul_left_comm a.T 2,mul_assoc 2 (r+1) (w a)]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hr)
    (advance_le a hr ht)) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr))

theorem first_len (hr : r+1 ≤ a.T) : (r+1)*v a+w a ≤ len a/16 := by
  have h := all_len a hr (t := 0) (Nat.zero_le _)
  have e := Nat.le_mul_of_pos_left (w a) (show 0 < r+1 by omega)
  rw [mul_assoc 2 (r+1) (w a)] at h
  omega

end Balance

end PolylogExtractors.Comparison

end

/-! ## The initial key at the staggered scale -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance

variable (a : AdviceRequest)

@[expose] def index := Tower.level (8*(D a+1))

@[expose] def key : Word (v a) → Word (a.p+a.p) → Word (D a) :=
  Cubic.eval (index a) (D a)

theorem starts : Starts (key a) := by
  have lo : 16*(D a+1) ≤ Tower.deg (index a) := by
    have := Tower.large (8*(D a+1))
    unfold index
    omega
  have has : Cubic.needed (index a) ≤ v a := by
    rw [Cubic.needed, Arc.headBits, Cubic.width, v]
    have hd : Tower.deg (index a) ≤ 6*(8*(D a+1)+1) := Tower.small _
    have := big a
    omega
  have := size_d a
  intro m
  exact cubic_starts (p := a.p) has (by omega) lo (m := m)

end Balance

end PolylogExtractors.Comparison

end

/-! ## Reducing the total error to two powers of two -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

private theorem polynomial {x y z a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hc : 3*a+1 ≤ b) :
    z + a*(3*(x*y+z)) ≤ x*(b*y)+b*z := by
  calc
    _ = x*((3*a+1)*y)+(3*a+1)*z-x*y := by ring
    _ ≤ _ := (sub_le_self _ (mul_nonneg hx hy)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hy) hx)
        (mul_le_mul_of_nonneg_right hc hz))

theorem absorb {x y : ℝ} {u H p h : ℕ} (hx : 0 ≤ x) (hc : 3*y+1 ≤ (2:ℝ)^u)
    (h₁ : u+100*p ≤ H) (h₂ : u+(h+2)/3 ≤ h/2) :
    1/(2:ℝ)^(h/2) + y*(3*(x*(1/2^H)+1/2^(h/2))) ≤
      x / 2^(100*p) + 1/(2:ℝ)^((h:ℝ)/3) := by
  refine (polynomial hx (by positivity) (by positivity) hc).trans (add_le_add ?_ ?_)
  · rw [div_eq_mul_one_div x]
    exact mul_le_mul_of_nonneg_left (History.Schedule.scaled_fee h₁) hx
  refine (History.Schedule.scaled_fee h₂).trans (one_div_le_one_div_of_le (by positivity) ?_)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
  exact_mod_cast (by omega : h ≤ (h+2)/3*3)

end PolylogExtractors.Comparison

end

/-! ## Error after the prescribed number of rounds -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance

variable (a : AdviceRequest)

theorem base_bits : 100*a.T*a.p ≤ bits a := by
  unfold bits
  exact Nat.mul_le_mul_left _ (by omega)

theorem ample : 100*a.p ≤ bits a :=
  (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ a.hT)).trans (base_bits a)

theorem factors (ht : a.T ≤ a.n) (hr : r+1 ≤ a.T) :
    3*((rounds a.T+1)*max 1 r)+1 ≤ 2^(4+(a.p+a.p)) := by
  have ht' := in_range a ht
  have bT := (below a.hT).trans ht'
  have q := rounds_bound a.T
  have e : rounds a.T+1 ≤ 3*2^a.p := by omega
  have f : max 1 r ≤ 2^a.p := by omega
  have g := Nat.mul_le_mul e f
  have h : 0 < 2^a.p*2^a.p := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  rw [pow_add,pow_add]
  rw [mul_assoc] at g
  omega

theorem aggregate (ht : a.T ≤ a.n) (hr : r+1 ≤ a.T) (hp : ∀ x y, 0 ≤ μ x y) :
    1/(2:ℝ)^(bits a/2) + ((rounds a.T:ℝ)+1) * ↑(max 1 r) * Stage.allowance μ (H a) (bits a) ≤
      total μ/2^(100*a.p) + 1/(2:ℝ)^((bits a:ℝ)/3) := by
  have h := pos a
  refine absorb (u := 4+(a.p+a.p)) (sum_nonneg fun x _ => sum_nonneg fun y _ => hp x y)
    ?_ ?_ ?_
  · exact_mod_cast factors a ht hr
  · unfold H
    omega
  · have := ample a
    omega

end Balance

end PolylogExtractors.Comparison

end

/-! ## One schedule suffices for all requested list sizes -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance
open Compression
variable (a : AdviceRequest)
variable (U : X → Y → Word n) (Z : Marks r → Word n →ₗ[𝔽] Word (v a))
variable (A : X → Marks r → Word a.p → Word a.p) (B : Y → Marks r → Word a.p → Word a.p)
variable (R : Reads (len a) (w a) (D a)) (O : Marks r → Word n →ₗ[𝔽] Word (len a))

omit [Fintype X] [Fintype Y] in
theorem space {t : ℕ} (hr : r+1 ≤ a.T) (ht : t ≤ rounds a.T) :
    ((Start.stage (key a) U Z A B).iter R O t).room (w a) (bits a) :=
  Stage.iter_room _ R O (Start.count _ _ _ _ _).le (all_room a hr ht)

theorem through (hr : r+1 ≤ a.T) (hp : ∀ x y, 0 ≤ μ x y)
    (e : Excludes S (bits a) μ U) (ht : HasCovers μ S (Z none) a.p)
    (hs : R.shortLaw q (H a)) (he : ∀ x y, μ x y ≠ 0 → R.longLaw (O none) (S x) J q (H a)) :
    mass μ (((Start.stage (key a) U Z A B).iter R O (rounds a.T)).fail R O S J q univ) ≤
      ((rounds a.T:ℝ)+1) * ↑(max 1 r) * Stage.allowance μ (H a) (bits a) := by
  have hc : (univ : Finset (Fin r)).card ≤ capacity (b a) (rounds a.T) := by
    rw [card_univ,Fintype.card_fin]
    exact (Nat.le_of_succ_le hr).trans (covers _)
  have w₀ := (read_width a).1
  have hw := (Nat.le_mul_of_pos_left (D a) (by decide : 0 < 80)).trans w₀
  simpa only [card_univ,Fintype.card_fin] using
    (Start.stage (key a) U Z A B).many R O (size_b a) hw (read_width a).2 e hp hs he
      (fun t hl => by rw [Stage.iter_len,Start.len];exact all_len a hr hl.le)
      (fun t hl => space a U Z A B R O hr hl.le)
      (Start.base _ _ _ _ _ R O (starts a) hp e (pos a) ht (power a) (overhead a)
        he (first_len a hr)) univ hc

end Balance

end PolylogExtractors.Comparison

end

/-! ## Validity and centered testing after the last read -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance
open Compression
variable (a : AdviceRequest)
variable (U : X → Y → Word n) (Z : Marks r → Word n →ₗ[𝔽] Word (v a))
variable (A : X → Marks r → Word a.p → Word a.p) (B : Y → Marks r → Word a.p → Word a.p)
variable (R : Reads (len a) (w a) (D a)) (O : Marks r → Word n →ₗ[𝔽] Word (len a))

@[expose] def emit := Six.cut (w a) a.d 0

theorem general (hn : a.T ≤ a.n) (hr : r+1 ≤ a.T) {ν : X → Y → ℝ}
    (ev : ∀ x y, |ν x y| ≤ μ x y)
    (e : Excludes S (bits a) μ U) (e' : Excludes S (bits a) ν U)
    (ht : HasCovers μ S (Z none) a.p)
    (hs : R.shortLaw q (H a)) (he : ∀ x y, μ x y ≠ 0 → R.longLaw (O none) (S x) J q (H a))
    (f : Y → Word a.d → (Fin r → Word a.d) → ℝ)
    (hf : ∀ y z b, |f y z b| ≤ 1) (hz : ∀ y b, ∑ z, f y z b = 0) :
    let D₀ := Start.stage (key a) U Z A B
    let g := D₀.reply R O (emit a) (rounds a.T)
    |∑ x, ∑ y, if Start.admissible (D₀.log.atPair x y)
      then ν x y * f y (g x y none) (fun j => g x y (some j)) else 0| ≤
      total μ/2^(100*a.p) + 1/(2:ℝ)^((bits a:ℝ)/3) := by
  have hp (x y) := (abs_nonneg _).trans (ev x y)
  have hD := a.hdp.trans (size_d a)
  refine le_trans ?_ (aggregate a hn hr hp)
  exact ((Start.stage (key a) U Z A B).test R O ev e' J q (emit a)
    (cut_onto (hD.trans (middle _))) hD _ (space a U Z A B R O hr le_rfl)
    Start.admissible f hf hz).trans (add_le_add le_rfl
      (through a U Z A B R O hr hp e ht hs he))

end Balance

end PolylogExtractors.Comparison

end
