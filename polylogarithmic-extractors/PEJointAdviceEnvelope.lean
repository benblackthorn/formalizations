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

/-- Weighted test of the distinguished and rival outputs on histories satisfying `P`. -/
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

/-- Output at a mark after `t` updates from its actual key. -/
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

/-- Tower level giving the cubic key map a field of binary degree ≥16(D+1). -/
@[expose] def index := Tower.level (8*(D a+1))

/-- Initial D-bit key computed by the cubic map from prefix and advice. -/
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

/-- Take the requested `d` bits from the start of the last long answer. -/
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

/-! # A single radius for all dimensions and both reads -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance

theorem gap_cost {s : Finset (Word (width r l))} (g : Gap r l J s)
    (x : Word l) (hx : cost J s (Flat.transpose (original r l) x) ≤ J) : x = 0 := by
  obtain ⟨f,hf,he⟩ := uses hx le_rfl g.1
  exact g.2 f hf x he

theorem radius_eq (a : AdviceRequest) (c : ℕ) : c*w a = radius a c*H a := by
  rw [factor_w,radius,mul_assoc]

theorem suitable (c₀ : ℕ) : ∃ c : ℕ, c₀ ≤ c ∧ 1 ≤ c ∧
    ∀ (i : Cases) (s : Supply),
    (reader i s).shortLaw (radius i.val c) (H i.val) ∧
    ∀ (r : ℕ) (S : Finset (Word (width r (len i.val)))),
      Gap r (len i.val) (entries i.val c) S →
      (reader i s).longLaw (original r (len i.val)) S
        (entries i.val c) (radius i.val c) (H i.val) := by
  obtain ⟨b₀,_,short⟩ := Avoid.avoid
  obtain ⟨c,hc,hp,long⟩ := Avoid.long (max c₀ b₀)
  refine ⟨c,(le_max_left _ _).trans hc,hp,?_⟩
  intro i s
  let a := i.val
  have hm := (height a).trans (middle a)
  constructor
  · intro n Z B C g hg hC ht
    have hq : b₀*w a ≤ radius a c*H a :=
      (Nat.mul_le_mul_right _ ((le_max_right _ _).trans hc)).trans_eq (radius_eq a c)
    have hd : 8*(10*D a) ≤ w a := by rw [← mul_assoc];exact (read_width a).1
    exact_mod_cast density_bound (k := 1)
      (by
        rw [one_mul]
        exact short (Z := Flat.transpose Z) (R := (reader i s).short)
          hg (large a) hm hq hd (short_strong i s) hC ht)
  intro r S hg B hB
  have h₁ : c*len a = c*len₀ a * H a := by rw [factor_l,mul_assoc]
  have h₂ : 8*(10*w a) ≤ len a := by rw [← mul_assoc]; exact fits a
  have h₃ : 4 ∣ w a := by
    rw [w,D]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide) _) _
  exact_mod_cast density_bound (k := 2)
    (long (Z := Flat.transpose (original r (len a))) (R := (reader i s).draw)
      (triangle _ S) (large a) (hm.trans (wide a)) h₁ (radius_eq a c) h₂
      ((large a).trans hm) h₃ (fits a) (long_strong i s) hB (gap_cost hg))

end Balance

end PolylogExtractors.Comparison

end

/-! ## Reading a tuple and the advice for each position -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance
open Compression
variable (a : AdviceRequest)

/-- Linear projection selecting one marked word from the packed input. -/
@[expose] def port (j : Marks r) : Word (width r l) →ₗ[𝔽] Word l where
  toFun := Replace.block j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Read the initial v-bit prefix of a specified marked word. -/
@[expose] def lead (j : Marks r) :=
  (Six.cut (len a) (v a) 0).comp (port j)

theorem cost_zero (S : Finset (Word (width r (len a)))) (hg : Gap r (len a) J S)
    (z : Word (v a)) (hz : cost J S (Flat.transpose (lead a (none : Marks r)) z) ≤ J) :
    z = 0 := by
  rw [lead,transpose_comp,LinearMap.comp_apply] at hz
  apply cut_onto (fits_v a)
  rw [map_zero]
  exact gap_cost hg _ hz

variable (U : X → Y → Bundle r (len a))
variable (A : X → Marks r → Word a.p → Word a.p) (B : Y → Marks r → Word a.p → Word a.p)

/-- Pack the distinguished word and rivals into one input for the linear queries. -/
abbrev words (x : X) (y : Y) := Replace.batch (U x y)

/-- Advice tags combining each word's prefix with both local replies. -/
abbrev names (x : X) (y : Y) :=
  named (fun z : X × Y => U z.1 z.2) (fun z => A z.1) (fun z => B z.2) (x,y)

/-- Initial comparison stage on packed words using the supplied key function. -/
abbrev frame {d : ℕ} (K : Word (v a) → Word (a.p+a.p) → Word d) :=
  Start.stage K (words a U) (lead a) A B

theorem on_port (x : X) (y : Y) (j : Marks r) :
    port j (words a U x y) = U x y j :=
  Replace.block_batch (U x y) j

theorem on_tag {d : ℕ} (K : Word (v a) → Word (a.p+a.p) → Word d)
    (x : X) (y : Y) (j : Marks r) :
    Start.tag ((frame a U A B K).log.atPair x y) j = names a U A B x y j := by
  let t := window a.p 0 (window (v a) 0 (port j (words a U x y)))
  change Fin.append t (A x j t + B y j t) = _
  dsimp only [t]
  rw [on_port,trim_trim (size_v _)]
  rfl

end Balance

end PolylogExtractors.Comparison

end

/-! ## The computation on an admissible tuple -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance
open Compression
variable (a : AdviceRequest) (R : Reads (len a) (w a) (D a))
variable (U : X → Y → Bundle r (len a))
variable (A : X → Marks r → Word a.p → Word a.p) (B : Y → Marks r → Word a.p → Word a.p)

/-- Initialize from prefix and advice, iterate the prescribed rounds and project the output. -/
@[expose] def answer (z : Word (len a)) (α : Word (a.p+a.p)) :=
  R.output (emit a) (rounds a.T) z (key a (window (v a) 0 z) α)

theorem allowed (x : X) (y : Y) :
    Start.admissible ((frame a U A B (key a)).log.atPair x y) ↔
      ∀ j, names a U A B x y (some j) ≠ names a U A B x y none := by
  simp only [Start.admissible,on_tag]

theorem reply (x : X) (y : Y) (j : Marks r)
    (hx : Start.admissible ((frame a U A B (key a)).log.atPair x y)) :
    (frame a U A B (key a)).reply R port (emit a) (rounds a.T) x y j =
      answer a R (U x y j) (names a U A B x y j) := by
  let i := (frame a U A B (key a)).log.atPair x y
  change R.output _ _ (port j (words a U x y))
    (key a (window (v a) 0 (port j (words a U x y))) (Start.distinguish i j)) = _
  rw [Start.admitted hx, on_port]
  rw [on_tag]
  rfl

end Balance

end PolylogExtractors.Comparison

end

/-! ## One program evaluates a label at a supplied index -/

section

namespace PolylogExtractors.Six
open Tower Module LinearMap
local notation "𝔽" => ZMod 2

/-- Read the first `deg j` bits of advice as a field element, padding with zeros if needed. -/
@[expose] def tag (j p : ℕ) : Word p →ₗ[𝔽] K j :=
  (bits j).symm.toLinearMap.comp (cut p (deg j) 0)

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ}
  {j r p l : X → ℕ} {i : X → Fin 6} {a x y : (z : X) → K (j z)}

theorem tag_program {b : (z : X) → Word (p z)}
    (h : Program N F (fun z => number (b z))) (u : Small N F (fun z => q (j z))) :
    Program N F (fun z => encoded (tag (j z) (p z) (b z))) :=
  Program.toField (j := j) (h.extract u.degree (.const 0))

end PolylogExtractors.Six

end

/-! ## A polynomial-time program for the one-graph map -/

section

namespace PolylogExtractors.Cubic

open Tower
open Arc (head headBits slate slate_apply tag)

/-- Read the binary coefficients in the smaller field and evaluate them at
the image of its generator. -/
private theorem embed_eq_point (j b : ℕ) (t : K j) :
    Vertex.embed j b t = point (bits j t) (alpha (j+b) ^ q b) := by
  conv => lhs; rw [Tower.expand t, map_sum]
  unfold point
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Bit.cases (bits j t i) with h | h
  · rw [h, zero_smul, zero_smul, map_zero]
  rw [h, one_smul, one_smul, map_pow, Vertex.generator]

section

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {j : X → ℕ}

private theorem q_add_small (hj : Small N F (fun x => q (j x))) (b : ℕ) :
    Small N F (fun x => q (j x + b)) :=
  (hj.mul (.const (q b))).agree fun _ => (pow_add 3 _ _).symm

private theorem embed_program (b : ℕ) (hj : Small N F (fun x => q (j x)))
    {t : (x : X) → K (j x)} (ht : Program N F (fun x => encoded (t x))) :
    Program N F (fun x => encoded (Vertex.embed (j x) b (t x))) := by
  have hb := q_add_small hj b
  have root := Program.rootPow hb (.const (q b))
  have h := Program.pointK hb hj.degree root (y := fun x => bits _ (t x)) ht
  exact h.agree fun _ => by rw [embed_eq_point]

variable {v : (x : X) → Word (headBits (j x))}

private theorem digit_program (hj : Small N F (fun x => q (j x)))
    (hv : Program N F (fun x => number (v x)))
    {i : X → Fin 7} (hi : Small N F (fun x => (i x).val)) :
    Program N F (fun x => encoded (Arc.digit (j x) (v x) (i x))) :=
  Program.toField (j := j) (hv.extract hj.degree (hi.mul hj.degree))

private theorem slate_program (hj : Small N F (fun x => q (j x)))
    (hv : Program N F (fun x => number (v x)))
    {a : (x : X) → K (j x)} (ha : Program N F (fun x => encoded (a x))) :
    Program N F (fun x => encoded (slate (a x) (Arc.digit (j x) (v x)))) := by
  have h₂ := q_add_small hj 2
  have seven : Small N F (fun _ => 7) := .const 7
  have coeff := digit_program (hj.ix (fun _ => 7)) (hv.ix _) (i := fun x => x.2) seven.index
  have term := Program.mulK (h₂.ix (fun _ => 7))
    (embed_program 2 (hj.ix _) coeff)
    (Program.rootPow (h₂.ix _) (seven.index.p.add (.const 1)))
  have low := Program.sumK h₂.degree seven
    (u := fun x i => Vertex.embed (j x) 2 (Arc.digit (j x) (v x) i) *
      alpha (j x + 2) ^ (i.val + 1)) term
  have c₅ := digit_program hj hv (i := fun _ => 5) (.const 5)
  have c₂ := digit_program hj hv (i := fun _ => 2) (.const 2)
  have c₈ := Program.addK hj.degree c₅ (Program.mulK hj ha c₂)
  have high := Program.mulK h₂ (embed_program 2 hj c₈) (Program.rootPow h₂ (.const 8))
  exact (Program.addK h₂.degree low high).agree fun _ => by rw [slate_apply]

private theorem cut_apply {n : ℕ} (d : ℕ) (w : Word n) :
    Six.cut n d 0 w = window d 0 w := rfl

private theorem project_program {d : X → ℕ} {t : (x : X) → K (big (j x))}
    (hd : Small N F d) (ht : Program N F (fun x => encoded (t x))) :
    Program N F (fun x => number (project (j x) (d x) (t x))) := by
  have h := Program.extract (a := fun x => bits (big (j x)) (t x)) ht hd (.const 0)
  refine h.agree fun x => ?_
  rw [project, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, cut_apply]

private theorem fixed_program {l d : X → ℕ} {w : (x : X) → Word (l x)}
    {s : (x : X) → K (big (j x))}
    (hh : Small N F (fun x => headBits (j x))) (hb : Small N F (fun x => q (big (j x))))
    (hd : Small N F d) (hw : Program N F (fun x => number (w x)))
    (hs : Program N F (fun x => encoded (s x))) :
    Program N F (fun x => number (fixed (j x) (d x) (s x) (w x))) := by
  have block (i : ℕ) : Program N F (fun x => encoded (data (j x) (l x) i (w x))) :=
    Program.toField (j := fun x => big (j x))
      (hw.extract hb.degree (hh.add ((Small.const i).mul hb.degree)))
  have g : Program N F (fun x => encoded (graph (j x) (l x) (s x) (w x))) :=
    Program.addK hb.degree (block 0) (Program.mulK hb hs (block 1))
  exact project_program (j := j) hd
    (Program.mulK hb (block 2) (Program.powK hb g (.const 3)))

end

/-- Only the extracted widths and offsets need polynomial bounds. The two
input programs already supply the encoded words, including any unused suffix. -/
theorem eval_program {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {j p d l : X → ℕ}
    {w : (x : X) → Word (l x)} {z : (x : X) → Word (p x)}
    (hj : Small N F (fun x => q (j x))) (hd : Small N F d)
    (hw : Program N F (fun x => number (w x))) (hz : Program N F (fun x => number (z x))) :
    Program N F (fun x => number (Cubic.eval (j x) (d x) (w x) (z x))) := by
  have hh : Small N F (fun x => headBits (j x)) := (Small.const 7).mul hj.degree
  have hb : Small N F (fun x => q (big (j x))) := q_add_small (q_add_small hj 2) 6
  have ha : Program N F (fun x => encoded (tag (j x) (z x))) := Six.tag_program hz hj
  have hv : Program N F (fun x => number (head (j x) (l x) (w x))) :=
    hw.extract hh (.const 0)
  exact fixed_program (s := fun x => slope (j x) (z x) (head (j x) (l x) (w x))) hh hb hd hw
    (embed_program 6 (q_add_small hj 2) (slate_program hj hv ha))

end PolylogExtractors.Cubic

end

/-! ## Evaluating the weighted comparison algorithm -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance
variable {N : X → ℕ} {F : X → ℕ → ℕ} {i : X → Cases}

theorem Input.initial (u : Input N F i)
    {z : (x : X) → Word (len (i x).val)} {α : (x : X) → Word ((i x).val.p+(i x).val.p)}
    (hz : Program N F (fun x => number (z x))) (hα : Program N F (fun x => number (α x))) :
    Program N F (fun x => number
      (key (i x).val (window (v (i x).val) 0 (z x)) (α x))) :=
  Cubic.eval_program (j := fun x => index (i x).val)
    (((Small.const 8).mul (u.size.add (.const 1))).qLevel) u.size
    (hz.extract u.prefixSize (.const 0)) hα

theorem machine (s : Supply) :
    Program (fun z : (i : Cases) × Word (len i.val) × Word (i.val.p+i.val.p) =>
        z.1.val.T + z.1.val.p)
      (fun z => registers (z.1.val.args ++ [number z.2.1, number z.2.2]))
      (fun z => number (answer z.1.val (reader z.1 s) z.2.1 z.2.2)) := by
  let X := (i : Cases) × Word (len i.val) × Word (i.val.p+i.val.p)
  let N := fun z : X => z.1.val.T + z.1.val.p
  let F := fun z : X => registers (z.1.val.args ++ [number z.2.1, number z.2.2])
  have h := Input.load (fun z : X => z.1) F (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have x : Program N F (fun i => number i.2.1) :=
    Program.reg 4 (fun _ => rfl) (h.length.b.word fun i => i.2.1)
  have z : Program N F (fun i => number i.2.2) :=
    Program.reg 5 (fun _ => rfl) ((h.half.add h.half).b.word fun i => i.2.2)
  have u := h.initial (z := fun i => i.2.1) (α := fun i => i.2.2) x z
  have hu := h.run s (z := fun i => i.2.1) x u
  exact (h.draw s hu x).extract h.out (.const 0)

end Balance

end PolylogExtractors.Comparison

end

/-! ## Common upper bounds for both lengths and the number of terms -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance

variable (a : AdviceRequest)

theorem first_budget : bits a ≤ len a := by
  have h₁ := size_d a
  have h₂ : D a ≤ b a * D a := Nat.le_mul_of_pos_left _ (size_b a)
  rw [bits,mul_comm 100 a.T,mul_assoc,len,mul_comm (2^32) a.T,mul_assoc,
    mul_assoc a.T,mul_assoc a.T,mul_assoc (2^32)]
  apply Nat.mul_le_mul_left
  rw [v,w,add_mul,mul_assoc 16]
  omega

theorem count_pos (c : ℕ) : c ≤ entries a c := by
  have h : 0 < len₀ a :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) a.hT) (size_b a)) (by decide)
  exact (Nat.le_mul_of_pos_right c h).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))

/-- Common constant in the T(⌊√T⌋ + 1) bounds for lengths and gap size. -/
@[expose] def price (c : ℕ) := 4*c*2^192*2000

theorem envelope {c : ℕ} (hc : 1 ≤ c) :
    let cost := price c*a.T*(a.T.sqrt+1)
    a.p ≤ len a ∧ len a ≤ cost*a.p ∧ 100*a.T*a.p ≤ bits a ∧ bits a ≤ cost*a.p ∧
    1 ≤ entries a c ∧ entries a c ≤ cost := by
  have e : entries a c * 2000 ≤ price c*a.T*(a.T.sqrt+1) := by
    have eq : entries a c * 2000 = price c*a.T*b a := by
      unfold price entries len₀
      ring
    rw [eq]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.sqrt_le_sqrt (Nat.sub_le a.T 1)) _)
  have u : len a ≤ price c*a.T*(a.T.sqrt+1)*a.p := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ e)
    rw [factor_l,H,mul_assoc (entries a c)]
    exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ hc).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)))
  exact ⟨(size_v a).trans (fits_v a),u,base_bits a,(first_budget a).trans u,
    hc.trans (count_pos a _),(Nat.le_mul_of_pos_right _ (by decide : 0 < 2000)).trans e⟩

end Balance

end PolylogExtractors.Comparison

end
