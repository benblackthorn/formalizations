module

public import PEField

public section
noncomputable section

/-! # Consecutive blocks and prefixes with zero padding -/

section

open Classical

namespace PolylogExtractors

variable {X Y Z : Type} {n f g h r : X → ℕ} {m : Y → ℕ}
  {v : X → ℕ → ℕ} {w : Y → ℕ → ℕ} {π : Y → X}

namespace Window

variable {n m d : ℕ}

theorem get (x : Word n) (i : Fin n) : digit x i.val = x i := by
  rw [digit,dite_eq_left i.isLt]

theorem val (x : Word n) (i : ℕ) : (digit x i).val = Place.get 2 (number x) i := by
  by_cases h : i < n
  · rw [digit,dite_eq_left h]
    exact (Place.number_read x ⟨i,h⟩).symm
  have b := Nat.pow_le_pow_right (n := 2) (by decide) (le_of_not_gt h)
  rw [digit,dite_eq_right h,Place.get,Nat.div_eq_of_lt ((Place.number_bound x).trans_le b)]
  rfl

theorem as_word (x : Word n) (d b : ℕ) :
    window d b x = Place.word d (number x / 2^b) := by
  funext i
  apply ZMod.val_injective
  rw [window,val,Place.word_val,Place.get,Place.get,Nat.div_div_eq_div_mul,pow_add]

theorem add (x y : Word n) (d b : ℕ) :
    window d b (x+y) = window d b x + window d b y := by
  funext i
  simp only [window,digit,Pi.add_apply]
  split <;> simp

theorem slice (h : d + m ≤ n) (x : Word d) :
    window d m (fun i : Fin n => digit x (i.val - m)) = x := by
  funext i
  rw [window,digit,dite_eq_left (show m + i.val < n by omega)]
  simp [get]

theorem onto (h : d ≤ n) : Function.Surjective (window (n := n) d 0) :=
  fun x => ⟨_,slice (m := 0) (by omega) x⟩

end Window

theorem Program.extract {a : (x : X) → Word (f x)} (p : Program n v (fun x => number (a x)))
    (t : Small n v r) (u : Small n v g) :
    Program n v (fun x => number (window (r x) (g x) (a x))) :=
  ((p.div u.shift).mod t.shift).agree fun _ => by rw [Window.as_word,Place.number_word]

theorem Program.atBit {a : (x : X) → Word (f x)} (p : Program n v (fun x => number (a x)))
    (u : Small n v g) :
    Program n v (fun x => (PolylogExtractors.digit (a x) (g x)).val) :=
  (p.digit (.const 2) u).agree fun _ => (Window.val _ _).symm

end PolylogExtractors

end

/-! ## The linear shear on a high-entropy word -/

section

namespace PolylogExtractors.Shear
open Tower Finset

/-- The binary field used for the last seed. -/
abbrev index (L : ℕ) := level (64*L)

/-- Binary extension degree determining the shear's seed and final block lengths. -/
abbrev width (L : ℕ) := deg (index L)

theorem width_le {L : ℕ} (hL : 1 ≤ L) : width L ≤ 4096*L := by
  unfold width index
  have := small (64*L)
  omega

theorem width_ge (L : ℕ) : 128*L ≤ width L := by
  unfold width index
  have := large (64*L)
  omega

/-- Start at degree one so that nonzero characters have no constant polynomial. -/
@[expose] def power (j : ℕ) (τ : Word (deg j)) (i : ℕ) :=
  bits j (((bits j).symm τ) ^ (i+1))

/-- Binary transpose of the polynomial evaluation on p coefficients. -/
@[expose] def transpose (j p : ℕ) (τ w : Word (deg j)) : Word p :=
  fun i => ∑ t, power j τ i.val t * w t

/-- The first p bits of the shear. All widths use the same final block. -/
@[expose] def R (L N p : ℕ) (τ : Word (width L)) (x : Word N) : Word p :=
  window p 0 x + transpose (index L) p τ (window (width L) (N - width L) x)

theorem transpose_add (j p : ℕ) (τ x y : Word (deg j)) :
    transpose j p τ (x+y) = transpose j p τ x + transpose j p τ y := by
  funext i
  simp only [transpose, Pi.add_apply, mul_add, sum_add_distrib]

theorem R_add (L N p : ℕ) (τ : Word (width L)) (x y : Word N) :
    R L N p τ (x+y) = R L N p τ x + R L N p τ y := by
  unfold R
  rw [Window.add, Window.add, transpose_add, add_add_add_comm]

end PolylogExtractors.Shear

end

/-! ## Exact lengths, including the two rounded halves -/

section

namespace PolylogExtractors.JointCells
namespace Layout

variable (p : CellCase)

/-- Precision exponent 128H times the combined input scale, observation length and loss. -/
abbrev L := p.precision
/-- Common error exponent 20L for the three linear reads. -/
abbrev V := 20*L p
/-- Seed bits reserved for the first linear read. -/
abbrev early := 2^160 * L p
/-- Final seed bits selecting the polynomial shear. -/
abbrev last := Shear.width (L p)
/-- Total joint seed length, including the shear seed. -/
abbrev d := early p + last p
/-- Label length sufficient to seed the long read at precision `V`. -/
abbrev g (C : ℕ) := C * V p * readRatio (V p) p.n
/-- Bits charged to the sources for seed, observation and additional output loss. -/
abbrev loss := d p + p.u + p.r
/-- First source's share of the pair loss, rounded down. -/
abbrev first := loss p / 2
/-- Second source's share of the pair loss, rounded up. -/
abbrev second := loss p - first p

/-- Entropy budget for the long read after reserving the label and 40L bits. -/
abbrev K (C k : ℕ) := k - g p C - 40*L p
/-- Long answer length after the 8V extraction loss. -/
abbrev N (C k : ℕ) := K p C k - 8*V p
/-- Sheared output length after subtracting the assigned loss and label length. -/
abbrev tail (C k l : ℕ) := k - l - g p C

/-- Dimension, moment and entropy bounds ensuring space for all three linear reads. -/
structure Space (C : ℕ) : Prop where
  hn : 1 ≤ p.n
  x : p.k₁ ≤ p.n
  y : p.k₂ ≤ p.n
  four : 4 ≤ p.H
  room : 100*g p C + 100*d p + 100*p.H*d p ≤ p.small

theorem scale_le (h : 4 ≤ p.H) : scale p.n + p.u + p.r ≤ L p :=
  Nat.le_mul_of_pos_left _ (by omega : 0 < 128*p.H)

theorem lower (h : 4 ≤ p.H) : 1 ≤ L p := by
  have e := scale_le p h
  unfold scale at e
  omega

theorem d_upper (h : 4 ≤ p.H) : d p ≤ 2^161 * L p := by
  have a := Shear.width_le (lower p h)
  change 2^160 * L p + Shear.width (L p) ≤ _
  omega

theorem big : 50000*L p ≤ d p :=
  (Nat.mul_le_mul_right _ (by decide : 50000 ≤ 2^160)).trans (Nat.le_add_right _ _)

theorem halves (h : 4 ≤ p.H) :
    200*L p+last p ≤ first p ∧ 200*L p+last p ≤ second p ∧
    second p ≤ loss p ∧ first p+second p = loss p := by
  have a : last p ≤ 4096*L p := Shear.width_le (lower p h)
  have t := big p
  unfold second first loss
  omega

end Layout
end PolylogExtractors.JointCells

end

/-! ## Width constraints of the three linear reads -/

section

namespace PolylogExtractors.JointCells.Layout.Space

variable {p : CellCase} {C k l : ℕ} (h : Space p C)

include h

theorem base : p.u+p.r+4 ≤ L p := by
  have t := scale_le p h.four
  unfold scale at t
  omega

theorem room_k (x : p.small ≤ k) : 100*g p C + 100*d p ≤ k := by
  have a := h.room
  omega

theorem available : p.u+p.r ≤ p.small := by
  have a := h.room
  have b := h.base
  have c := big p
  omega

theorem early_key : max (10*g p C) (g p C + 4*V p) ≤ p.small/4 := by
  have a := h.room
  have c := big p
  unfold V
  omega

theorem reserve : g p C + p.small/4 + 10*p.H*d p + 1 ≤ p.small := by
  have a := h.room
  have b := lower p h.four
  have c := big p
  rw [Nat.mul_assoc 100 p.H] at a
  rw [Nat.mul_assoc 10 p.H]
  omega

theorem read_room (x : p.small ≤ k) :
    p.small/4 ≤ k-p.u-V p ∧ 8*V p ≤ K p C k ∧ K p C k ≤ k-g p C-V p ∧
      loss p+g p C ≤ k := by
  have a := h.room_k x
  have b := h.base
  have c := big p
  unfold V K loss
  omega

theorem shear_room (x : p.small ≤ k) (a : 200*L p + last p ≤ l) :
    tail p C k l + last p ≤ N p C k := by
  have b := h.room_k x
  have c := big p
  have u : last p ≤ d p := Nat.le_add_left _ _
  have r : last p ≤ 4096*L p := Shear.width_le (lower p h.four)
  unfold N K V tail
  omega

theorem lengths :
    (d p + (g p C + (tail p C p.k₁ (first p) + (g p C + tail p C p.k₂ (second p)))) =
      p.length .pair p.r) ∧
    (d p + (g p C + tail p C p.k₁ (loss p)) = p.length .sum p.r) := by
  have x := (h.read_room (min_le_left p.k₁ p.k₂)).2.2.2
  have y := (h.read_room (min_le_right p.k₁ p.k₂)).2.2.2
  have a := (halves p h.four).2.2.2
  unfold loss at x y a
  simp only [Context.length,Context.available,cond,tail,loss]
  omega

theorem scale_N (x : k ≤ p.n) : scale (N p C k) ≤ L p := by
  have u : N p C k ≤ p.n := by unfold N K;omega
  apply le_trans _ (scale_le p h.four)
  unfold scale
  have e := Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 u)
  omega

end PolylogExtractors.JointCells.Layout.Space

end

/-! ## The first short-seed family -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

/-- Hash parameters and output length j with scale n ≤ u and max(10j, j + 4u) ≤ k. -/
abbrev Request := {i : Hash × ℕ // scale i.1.n ≤ i.1.u ∧
    max (10*i.2) (i.2 + 4*i.1.u) ≤ i.1.k}

/-- Computable strong linear extractors using at most 2^150 · u seed bits. -/
structure Supply where
  /-- Seed length needed for the requested short output. -/
  size : Request → ℕ
  bound : ∀ i, size i ≤ 2^150 * i.val.1.u
  bits : Program (fun i : Request => i.val.1.n)
    (fun i => registers (i.val.1.args ++ [i.val.2])) size
  /-- Seeded linear map producing the requested number of bits. -/
  out : (i : Request) → Word (size i) → Word i.val.1.n → Word i.val.2
  law : ∀ i, Strong (out i) i.val.1.k i.val.1.u
  cost : Program (fun z : (i : Request) × Word (size i) × Word i.val.1.n => z.1.val.1.n)
    (fun z => registers ((z.1.val.1.args ++ [z.1.val.2]) ++ [number z.2.1, number z.2.2]))
    (fun z => number (out z.1 z.2.1 z.2.2))

theorem supply (h : StaggeredReads) : Nonempty Supply := by
  obtain ⟨_,_,⟨s,e,p,R,hR,t⟩,_⟩ := h
  exact ⟨s,e,p,R,hR,t⟩

end PolylogExtractors.Comparison

end

/-! ## The three supplied programs, with their original argument lists -/

section

open Classical
namespace PolylogExtractors.JointCells

/-- Long read parameters with `u` at least the input scale and 8u ≤ k. -/
abbrev LongRequest := {p : Hash // scale p.n ≤ p.u ∧ 8*p.u ≤ p.k}

/-- Computable strong linear extractors losing 8u bits with a logarithmic seed factor. -/
structure LongRead (C : ℕ) where
  /-- Seed length bounded using the precision and the ratio k/u. -/
  size : LongRequest → ℕ
  bound : ∀ i, size i ≤ C * i.val.u * readRatio i.val.u i.val.k
  bits : Program (fun i : LongRequest => i.val.n) (fun i => registers i.val.args) size
  /-- Seeded linear map retaining k − 8u output bits. -/
  out : (i : LongRequest) → Word (size i) → Word i.val.n → Word (i.val.k - 8*i.val.u)
  law : ∀ i, Strong (out i) i.val.k i.val.u
  cost : Program (fun z : (i : LongRequest) × Word (size i) × Word i.val.n => z.1.val.n)
    (fun z => registers (z.1.val.args ++ [number z.2.1, number z.2.2]))
    (fun z => number (out z.1 z.2.1 z.2.2))

/-- Joint seed generator and both strong linear extractor families for the cell construction. -/
structure Kit (A : ℕ) where
  /-- Positive multiplier in the joint seed entropy requirement. -/
  J : ℕ
  /-- Positive constant controlling the long read seed length. -/
  C : ℕ
  hj : 1 ≤ J
  hc : 1 ≤ C
  /-- Short output extractors used to generate labels. -/
  early : Comparison.Supply
  /-- Long output extractors applied before the polynomial shear. -/
  late : LongRead C
  /-- Computable seed map tested jointly with evaluations at changed arguments. -/
  G : (i : JointCases A J) → Word i.val.n → Word i.val.d
  law : ∀ i : JointCases A J, i.val.joint (G i)
  cost : Program (fun z : (i : JointCases A J) × Word i.val.n => z.1.val.n)
    (fun z => registers (z.1.val.args ++ [number z.2]))
    (fun z => number (G z.1 z.2))

theorem kit_of {A : ℕ} (j : JointSeed A) (h : StaggeredReads) : Nonempty (Kit A) := by
  obtain ⟨J,hj,G,l,p⟩ := j
  obtain ⟨early⟩ := Comparison.supply h
  obtain ⟨C,hc,_,b,e,r,Q,u,v⟩ := h
  exact ⟨⟨J,C,hj,hc,early,⟨b,e,r,Q,u,v⟩,G,l,p⟩⟩

end PolylogExtractors.JointCells

end

/-! ## Paying for a logarithmic seed from the entropy rate -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
variable {n k V T H ρ A d W : ℕ}

namespace Bill

private theorem growth {x : ℕ} (hx : 10 ≤ x) : 2*(x+1)^2 ≤ 2^x := by
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ x h ih =>
    rw [pow_succ]
    exact le_trans (by nlinarith : 2*(x+1+1)^2 ≤ 2*(x+1)^2*2)
      (Nat.mul_le_mul_right _ ih)

theorem rate (hv : 1 ≤ V) (ht : 1 ≤ T) (hk : 10*(T*V) ≤ k)
    (hn : T^2*V*n ≤ k*k) : T*V*readRatio V n ≤ k := by
  let x := k/(T*V)
  have htv : 0 < T*V := Nat.mul_pos ht hv
  have hx : 10 ≤ x := (Nat.le_div_iff_mul_le htv).mpr hk
  have hu : k < (x+1)*(T*V) := (Nat.div_lt_iff_lt_mul htv).mp (Nat.lt_succ_self x)
  have hi : n < (x+1)^2*V := by
    refine Nat.lt_of_mul_lt_mul_left (a := T^2*V) ?_
    refine lt_of_le_of_lt hn (lt_of_lt_of_eq (Nat.mul_self_lt_mul_self hu) ?_)
    ring
  have hr : max 1 ((n+V-1)/V) ≤ (x+1)^2 := by
    refine max_le (Nat.pow_pos (Nat.succ_pos _)) ?_
    rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hv,Nat.succ_mul]
    omega
  have hm : readRatio V n ≤ x := by
    have hu : (x+1)^2 ≤ 2^(x-1) := by
      have t := growth hx
      have e : 2^x = 2*2^(x-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
      rw [e] at t
      omega
    have hz := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (hr.trans hu)
    unfold readRatio
    omega
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le htv).mp hm

end Bill

end PolylogExtractors.JointCells

end
