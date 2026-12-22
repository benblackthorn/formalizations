module

public import PEVaryRowAdviser

public section
noncomputable section

/-! # Choosing a common precision for the names in both constructions -/

section

namespace PolylogExtractors.Vary

open Tower

/-- No advice or direction choice enters the value of P. -/
@[expose] def precision (p : Seed) := scale p.n + p.a + p.d

/-- The fields used for selecting a projection and for the short names. -/
@[expose] def field (B : ℕ) (p : Seed) := level (B * precision p)
/-- Tower level for polynomial names chosen from ten times the selector field degree. -/
@[expose] def key (B : ℕ) (p : Seed) := level (10*deg (field B p))

/-- Seed parameters and compression dimensions satisfying the comparison budget in either
construction. -/
structure Plan (u : Adviser) (B : ℕ) where
  /-- Requested lengths, source entropy, error exponent, change limit and test log rank. -/
  p : Seed
  /-- Tower level for the field product that compresses a projection. -/
  i : ℕ
  /-- Maximum number of blocks compared together, including the distinguished block. -/
  t : ℕ
  /-- Positive factor scaling the reciprocal spread parameter in the comparison. -/
  D : ℕ
  /-- Multiplier bounding log rank per bit of approximation precision. -/
  L : ℕ
  base : 2^19 ≤ B
  input : 1 ≤ p.n
  output : 1 ≤ p.d
  size : p.k ≤ p.n
  count : 1 ≤ t
  slope : 1 ≤ D
  rank : 1 ≤ L
  label : budget u.c (2^10*B) (precision p) t D L ≤ deg i + deg i
  entropy : budget u.c (2^10*B) (precision p) t D L ≤ p.k

namespace Plan

variable {u : Adviser} {B : ℕ} (w : Plan u B)

/-- Input length scale 20+⌈log₂(2n)⌉ shared by both constructions. -/
abbrev Λ := scale w.p.n
/-- Sum of the logarithmic input scale, error exponent and output length. -/
abbrev P := precision w.p
/-- Projected bit length spanning two elements of the compression field. -/
abbrev m := deg w.i + deg w.i
/-- Tower level obtained by scaling the common precision by B. -/
abbrev index := field B w.p
/-- Degree of the field used for projection indices. -/
abbrev s := deg w.index
/-- Tower level for evaluating input polynomials at compressed prefixes. -/
abbrev j := key B w.p
/-- Bits in each half of a name, between 20s and 128s. -/
abbrev b := deg w.j

theorem log_pos : 20 ≤ w.Λ := by unfold Λ scale; omega

theorem params : w.Λ ≤ w.P ∧ w.p.a ≤ w.P ∧ w.p.d ≤ w.P := by
  unfold P precision Λ
  omega

theorem lower : 2^20*w.P ≤ w.s := by
  have a := large (B*w.P)
  have c := Nat.mul_le_mul_right w.P w.base
  change 2^20*w.P ≤ deg (level (B*w.P))
  omega

theorem upper : w.s ≤ 2^3*(B*w.P) := by
  have a := w.params.1
  have d := w.log_pos
  have c := Nat.mul_le_mul_right w.P w.base
  exact (small (B*w.P)).trans (by omega)

theorem key_range : 20*w.s ≤ w.b ∧ w.b ≤ 2^7*w.s := by
  have a := large (10*w.s)
  have b := small (10*w.s)
  have c : 0 < w.s := degree_pos _
  change _ ≤ deg (level (10*w.s)) ∧ deg (level (10*w.s)) ≤ _
  omega

theorem key_lower : w.P ≤ w.s ∧ w.s ≤ w.b ∧ w.Λ + w.Λ + (w.p.a+5) ≤ w.b := by
  have a := w.params
  have b := w.log_pos
  have c := w.lower
  have d := w.key_range
  omega

theorem numeric : Numeric u.c (2^10*B) w.P w.t w.D w.L w.m w.p.k w.b := by
  refine ⟨u.pos,w.count,w.slope,w.rank,degree_pos _,?_,w.label,w.entropy⟩
  have h := w.key_range.2
  have e := w.upper
  rw [Nat.mul_assoc]
  omega

theorem limit : w.t ≤ w.p.n := w.numeric.size.trans w.size
theorem fits : w.P ≤ w.p.n := by
  have b := w.numeric.bits_in.trans w.size
  have c := w.key_lower
  omega

/-- Request advice for up to t blocks with b-bit prefixes and d-bit replies. -/
@[expose] def request : Comparison.Cases := by
  have a := w.params
  have b := w.key_lower
  exact ⟨⟨w.p.n,w.t,w.b,w.p.d,w.input,w.count,a.1.trans (b.1.trans b.2.1),
    w.output,a.2.2.trans (b.1.trans b.2.1)⟩,w.limit⟩

/-- Compressed product length selected by the adviser for this plan. -/
abbrev l := u.l w.request
/-- Fourier error exponent prescribed for comparisons in this plan. -/
abbrev h := u.h w.request
/-- Length of exceptional frequency lists covered by the adviser's separation condition. -/
abbrev J := u.J w.request

theorem bounds : Bounds u.c w.t w.b w.l w.h w.J := u.sizes w.request

theorem controls {r : ℕ} (hr : r+1 ≤ w.t) :
    Comparison.Controls r w.l w.b w.p.d w.h w.J (u.G w.request) :=
  u.law _ r hr

theorem height : 8192*w.h ≤ w.m ∧ 8192*w.h ≤ w.p.k ∧ 8192*w.l ≤ w.m := by
  have a := w.bounds.finish
  have b := w.bounds.last
  have e := w.numeric.room_in
  have f := w.numeric.room_out
  omega

theorem output_size : w.l ≤ deg w.i := by
  have h := w.height.2.2
  unfold m at h
  omega

theorem strong : w.t*w.s ≤ w.h ∧ w.t*w.P ≤ w.h := by
  have a := Nat.mul_le_mul_left w.t w.key_lower.2.1
  have b := Nat.mul_le_mul_left w.t w.key_lower.1
  have c := w.bounds.start
  rw [Nat.mul_assoc] at c
  omega

end Plan
end PolylogExtractors.Vary

end

/-! ## Calling the joint selector at a common multiple of its field width -/

section

namespace PolylogExtractors.Vary

open Tower

/-- Uniform projection selector with domination and simultaneous rank guarantees, together with
their constants. -/
structure Picker where
  /-- Factor setting the basic row width that must divide the selector output length. -/
  c : ℕ
  /-- Entropy multiplier for domination when either summand is disclosed. -/
  C : ℕ
  pos : 1 ≤ C
  /-- Coefficient in the logarithmic rank bound for testing several selector answers jointly. -/
  W : ℝ
  /-- Map each admissible input to the bits specifying its projection. -/
  σ : (p : SelectorCases c) → Word p.val.n → Word p.val.s
  law : ∀ p, SelectorDomination C (σ p) ∧ MultiSelectorRank W (σ p)
  run : Program (fun z : (p : SelectorCases c) × Word p.val.n => z.1.val.n+z.1.val.s)
    (fun z => registers [z.1.val.n,z.1.val.s,number z.2]) (fun z => number (σ z.1 z.2))

theorem picker (a : JointProjectionSelector) : Nonempty Picker := by
  obtain ⟨c,C,_,hC,W,_,σ,law,run⟩ := a
  exact ⟨c,C,hC,W,σ,law,run⟩

namespace Picker
variable (v : Picker)

/-- Precision multiplier large enough for both the selector width and the 2¹⁹ minimum. -/
@[expose] def B := max (2^19) v.c
/-- Positive integer upper bound on the simultaneous rank coefficient W. -/
@[expose] def H := max 1 ⌈v.W⌉₊

theorem base : 2^19 ≤ v.B := le_max_left _ _
theorem scale_pos : 1 ≤ v.H := le_max_left _ _

/-- Admissible selector dimensions with output length equal to the projection index field degree. -/
@[expose] def shape (p : Seed) (hn : 1 ≤ p.n) : SelectorCases v.c := by
  have a : v.c * scale p.n ≤ v.B * precision p :=
    Nat.mul_le_mul (le_max_right _ _) (by unfold precision; omega)
  have dvd : selectorWidth v.c p.n ∣ deg (field v.B p) :=
    Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 (Nat.clog_mono_right 3 a))
  exact ⟨⟨p.n,_⟩,hn,dvd,Nat.le_of_dvd (degree_pos _) dvd⟩

theorem dom {p : Seed} (hn : 1 ≤ p.n)
    (paid : v.C*deg (field v.B p)*scale p.n^2 ≤ p.k) :
    Folded.Domination p.k ((2:ℝ)^(9*deg (field v.B p)/100)) (1/2^(2*deg (field v.B p)))
      (v.σ (v.shape p hn)) := by
  intro μ ν hμ hν
  exact (v.law _).1 μ ν (Compression.source_mono hμ paid) (Compression.source_mono hν paid)

theorem program {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ}
    (w : X → SelectorCases v.c) (z : (x : X) → Word (w x).val.n)
    (hn : Small N F (fun x => (w x).val.n)) (hs : Small N F (fun x => (w x).val.s))
    (hz : Program N F (fun x => number (z x))) :
    Program N F (fun x => number (v.σ (w x) (z x))) := by
  refine v.run.runComputed (fun x => ⟨w x,z x⟩) (hn.add hs).b 3 ?_ ?_
  · intro i
    match i with
    | 0 => exact hn.p
    | 1 => exact hs.p
    | 2 => exact hz
    | _+3 => exact .const 0
  · intro x i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
    rfl

end Picker
end PolylogExtractors.Vary

end

/-! ## Paying the two costs of the logarithmic alternative -/

section

namespace PolylogExtractors.Vary

open Tower

/-- Entropy multiplier covering both the weighted comparison and selector domination. -/
@[expose] def logFee (u : Adviser) (v : Picker) :=
  5*overhead u.c (2^10*v.B)*(4096*v.H)^2 + v.C*8*v.B

theorem logFee_pos (u : Adviser) (v : Picker) : 1 ≤ logFee u v := by
  have h₁ := v.pos
  have h₂ := v.base
  have := Nat.mul_pos (Nat.mul_pos h₁ (by decide : 0 < 8))
    ((by decide : 0 < 2^19).trans_le h₂)
  unfold logFee
  omega

/-- Seed request whose entropy meets the bound for selecting a single folded projection. -/
structure LogCase (u : Adviser) (v : Picker) where
  /-- Seed parameters subject to the logarithmic construction's entropy bound. -/
  p : Seed
  input : 1 ≤ p.n
  output : 1 ≤ p.d
  size : p.k ≤ p.n
  entropy : logFee u v * p.price * (p.ρ + scale p.n^2)^2 ≤ p.k

namespace LogCase
variable {u : Adviser} {v : Picker} (w : LogCase u v)

/-- Maximum evaluation count, including the original and R changed inputs. -/
abbrev t := w.p.R+1
/-- Tower level for compression determined by the integer quotient ⌊k/16⌋. -/
abbrev i := level (w.p.k/16)
/-- Rank allowance combining the test's log rank with the cost of selector constraints. -/
abbrev L := 4096*(v.H*(w.p.ρ+scale w.p.n^2))

theorem logRank : 1 ≤ w.L := by
  have h : 1 ≤ scale w.p.n := by unfold scale; omega
  exact Nat.mul_pos (by decide) (Nat.mul_pos v.scale_pos
    ((Nat.pow_pos h (n := 2)).trans_le (Nat.le_add_left _ _)))

theorem paid :
    5*budget u.c (2^10*v.B) (precision w.p) w.t 1 w.L ≤ w.p.k := by
  apply le_trans _ w.entropy
  unfold logFee
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.le_add_right _ _)))
  unfold budget precision indexLog Seed.price t L
  ring

theorem range : w.p.k ≤ 5*(deg w.i+deg w.i) ∧ 5*(deg w.i+deg w.i) ≤ 4*w.p.k := by
  have d := large (w.p.k/16)
  have e := small (w.p.k/16)
  have hp : 20 ≤ precision w.p := by unfold precision scale; omega
  have h₁ := Nat.mul_pos (by decide : 0 < 2^10) ((by decide : 0 < 2^19).trans_le v.base)
  have h₂ := overhead_pos u.pos h₁
  have H : 4096 ≤ w.L := Nat.le_mul_of_pos_right _ (Nat.mul_pos v.scale_pos
    ((Nat.pow_pos (by unfold scale; omega : 0 < scale w.p.n)
      (n := 2)).trans_le (Nat.le_add_left _ _)))
  have z : w.L^2 ≤ budget u.c (2^10*v.B) (precision w.p) w.t 1 w.L := by
    apply Nat.le_mul_of_pos_left
    have a := log_pos (Nat.succ_pos w.p.R)
    unfold t
    positivity
  have := (Nat.le_self_pow (by decide : 2 ≠ 0) w.L).trans z
  have p := w.paid
  unfold i
  omega

/-- Comparison plan with one selected projection per evaluation and D = 1. -/
@[expose] def job : Plan u v.B :=
  ⟨w.p,w.i,w.t,1,w.L,v.base,w.input,w.output,w.size,Nat.succ_pos _,le_rfl,w.logRank,
    Nat.le_of_mul_le_mul_left (w.paid.trans w.range.1) (by decide),by have := w.paid; omega⟩

theorem selection : v.C*w.job.s*scale w.p.n^2 ≤ w.p.k := by
  have cap : precision w.p ≤ w.p.price := by
    refine (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos w.p.R) (n := 4))).trans ?_
    exact Nat.le_mul_of_pos_right _ (log_pos (Nat.succ_pos w.p.R))
  have h : scale w.p.n^2 ≤ (w.p.ρ + scale w.p.n^2)^2 :=
    (Nat.le_add_left _ _).trans (Nat.le_self_pow (by decide) _)
  have b := w.job.upper
  calc
    _ ≤ v.C*(8*(v.B*precision w.p))*scale w.p.n^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b)
    _ = v.C*8*v.B*precision w.p*scale w.p.n^2 := by ring
    _ ≤ logFee u v*w.p.price*(w.p.ρ+scale w.p.n^2)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_left _ _) cap) h
    _ ≤ _ := w.entropy

end LogCase
end PolylogExtractors.Vary

end

/-! ## Cost of moving the whole table of directions through the logarithm -/

section

namespace PolylogExtractors.Rate

variable {n k T L B : ℕ}

theorem shifted_log (ht : 1 ≤ T) (hl : 1 ≤ L) :
    Nat.clog 2 (2*(L*T)) ≤ L * Nat.clog 2 (2*T) := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [mul_comm L (Nat.clog ..), pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (2*T)) L)
  rw [mul_left_comm]
  induction L, hl using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    rw [Nat.succ_mul, pow_succ]
    have h : 2*T ≤ l*(2*T) := Nat.le_mul_of_pos_left _ hl
    have b := Nat.mul_le_mul_left ((2*T)^l) (show 2 ≤ 2*T by omega)
    omega

theorem reduce_exponent {x y a b : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hab : a ≤ b)
    (h : x * (2*n)^b ≤ y * k^b) : x * (2*n)^a ≤ y * k^a := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  simp only [pow_add, ← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show k ≤ 2*n by omega) d)).trans h)
    (Nat.pow_pos hk)

end PolylogExtractors.Rate

end

/-! ## Cost of replacing the selector by a list of projections -/

section

namespace PolylogExtractors.Vary

/-- Integer strictly above (2n/k)ᴮ for positive k, bounding the cost of multiple directions. -/
@[expose] def inflate (B n k : ℕ) := (2*n)^B/k^B+1

variable {B n k m T L : ℕ}

theorem inflate_pos (B n k : ℕ) : 1 ≤ inflate B n k := Nat.succ_pos _

theorem inflate_lb (B n : ℕ) (hk : 1 ≤ k) : (2*n)^B ≤ inflate B n k * k^B := by
  apply Nat.le_of_lt
  rw [← Nat.div_lt_iff_lt_mul (Nat.pow_pos hk)]
  exact Nat.lt_succ_self _

theorem inflate_upper (B : ℕ) (hkn : k ≤ n) : inflate B n k * k^B ≤ 2*(2*n)^B := by
  rw [inflate,add_mul,one_mul,two_mul ((2*n)^B)]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.pow_le_pow_left (by omega) _)

theorem inflate_rows (hk : 1 ≤ k) (h : L*k^B ≤ (2*n)^B) : L ≤ inflate B n k :=
  Nat.le_of_mul_le_mul_right (h.trans (inflate_lb B n hk)) (Nat.pow_pos hk)

theorem inflate_fits (hk : 1 ≤ k) (h : n*k^B ≤ m*(2*n)^B) : n ≤ inflate B n k*m := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hk : 0 < k^B)
  rw [Nat.mul_comm _ m,Nat.mul_assoc]
  exact h.trans (Nat.mul_le_mul_left _ (inflate_lb B n hk))

theorem inflate_cost (B : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (ht : 1 ≤ T) (hl : 1 ≤ L) (h : L*k^B ≤ (2*n)^B) :
    (L*T)^4 * indexLog (L*T) * inflate B n k^3 * k^(B*8) ≤
    2^8*T^4*indexLog T*(2*n)^(B*8) := by
  let D := inflate B n k
  have log : indexLog (L*T) ≤ L*indexLog T := Rate.shifted_log ht hl
  have bits : (D*k^B)^8 ≤ (2*(2*n)^B)^8 :=
    Nat.pow_le_pow_left (inflate_upper B hkn) 8
  have rows : L^5 ≤ D^5 := Nat.pow_le_pow_left (inflate_rows hk h) 5
  calc
    _ ≤ (L*T)^4 * (L*indexLog T) * D^3 * k^(B*8) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ log))
    _ = T^4 * indexLog T * D^3 * k^(B*8) * L^5 := by ring
    _ ≤ T^4 * indexLog T * D^3 * k^(B*8) * D^5 := Nat.mul_le_mul_left _ rows
    _ = T^4 * indexLog T * (D*k^B)^8 := by rw [pow_mul]; ring
    _ ≤ T^4 * indexLog T * (2*(2*n)^B)^8 := Nat.mul_le_mul_left _ bits
    _ = _ := by rw [pow_mul]; ring

end PolylogExtractors.Vary

end

/-! # The list alternative of the seed -/

section

namespace PolylogExtractors.Vary

open Tower

/-- Seed requests meeting the entropy requirement with penalty (n/k)ᴬ. -/
abbrev RateCases (A C : ℕ) :=
  {p : Seed // 1 ≤ p.n ∧ 1 ≤ p.a ∧ 1 ≤ p.d ∧ p.k ≤ p.n ∧ 1 ≤ p.k ∧
    C * p.price * (p.ρ + 1)^2 * p.n^A ≤ p.k * p.k^A}

/-- One program supplies seeds satisfying the joint guarantee throughout the entropy rate regime. -/
@[expose] def WithRows (A C : ℕ) : Prop :=
  ∃ G : (p : RateCases A C) → Word p.val.n → Word p.val.d,
    (∀ p : RateCases A C, p.val.joint (G p)) ∧
    Program (fun z : (p : RateCases A C) × Word p.val.n => z.1.val.n)
      (fun z => registers (z.1.val.args ++ [number z.2])) (fun z => number (G z.1 z.2))

/-- Seed parameters and projection dimensions with sufficient entropy to compare every row and
change. -/
structure Wide (u : Adviser) where
  /-- Seed request to be realized by summing replies from all projection rows. -/
  p : Seed
  input : 1 ≤ p.n
  output : 1 ≤ p.d
  size : p.k ≤ p.n
  pos : 1 ≤ p.k
  /-- Tower level determining the two field blocks of each projected word. -/
  i : ℕ
  /-- Number of projection rows summed in the seed. -/
  L : ℕ
  rows : 1 ≤ L
  /-- Positive multiplier ensuring both entropy and projection width are at least n/D. -/
  D : ℕ
  slope : 1 ≤ D
  width : p.n ≤ D * (deg i+deg i)
  ratio : p.n ≤ D * p.k
  paid : budget u.c (2^10*2^19) (precision p) (L*(p.R+1)) D (4096*(p.ρ+1)) ≤
    min p.k (deg i+deg i)

namespace Wide
variable {u : Adviser} (w : Wide u)

/-- Maximum number of comparisons counting each row for every original or changed evaluation. -/
abbrev t := w.L*(w.p.R+1)
/-- Bits in one row's projection, twice the compression field degree. -/
abbrev m := deg w.i+deg w.i
theorem count : 1 ≤ w.t := Nat.mul_pos w.rows (Nat.succ_pos _)

/-- Comparison plan for all rows using rank coefficient 4096(ρ+1). -/
@[expose] def job : Plan u (2^19) :=
  ⟨w.p,w.i,w.t,w.D,4096*(w.p.ρ+1),le_rfl,w.input,w.output,w.size,w.count,w.slope,
    Nat.mul_pos (by decide) (Nat.succ_pos _),w.paid.trans (min_le_right _ _),
    w.paid.trans (min_le_left _ _)⟩

theorem rows_le : w.L ≤ w.p.n :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos w.p.R)).trans w.job.limit

theorem words_le : w.p.R+1 ≤ w.t := Nat.le_mul_of_pos_left _ w.rows

theorem hsmall : 8192*w.job.h ≤ w.p.k := w.job.height.2.1

theorem minimum : (w.p.R+1)*(scale w.p.n + w.p.a + w.p.d) ≤ w.job.h :=
  (Nat.mul_le_mul_right _ w.words_le).trans w.job.strong.2

theorem total_le : w.t ≤ w.job.h :=
  (Nat.le_mul_of_pos_right _ (show 0 < precision w.p by unfold precision scale; omega)).trans
    w.job.strong.2

end Wide

theorem ratio_le {n k B : ℕ} (hb : 1 ≤ B) (hk : 1 ≤ k) (hkn : k ≤ n) :
    n ≤ inflate B n k * k := by
  apply inflate_fits hk
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [pow_succ,pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ k]
  exact Nat.mul_le_mul_left _ (by
    rw [Nat.mul_comm n]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega))

end PolylogExtractors.Vary

end

/-! ## Programs under a decidable promise -/

section

namespace PolylogExtractors.Program

variable {X : Type} {n f g h : X → ℕ} {v : X → ℕ → ℕ}

theorem under {P : X → Prop} [DecidablePred P]
    (test : Program n v (fun x => if P x then 1 else 0))
    (run : Program (fun y : Subtype P => n y.val) (fun y => v y.val) (fun y => h y.val)) :
    Program n v (fun x => if P x then h x else 0) := by
  let r (x : X) : ℕ := if P x then 1 else 0
  let state (x : X) (j : ℕ) := if j = 0 then 0 else h x
  have active (x : X) (j : ℕ) (hj : j < r x) : P x := by
    by_contra hx
    simp [r,hx] at hj
  have size : Space n r state := by
    obtain ⟨c,hc⟩ := run.fits
    refine ⟨c,fun x j hj => ?_⟩
    unfold state
    split
    · exact Nat.pow_pos (by decide)
    next hn => exact hc ⟨x,active x 0 (by omega)⟩
  have count : Bounded n r :=
    (Bounded.const 1).of_le fun x => by unfold r; split <;> decide
  have body : Program (fun z : Steps r => n z.1) (localFile v r state)
      (fun z => state z.1 (z.2.val+1)) :=
    run.lift (w := localFile v r state) (m := fun z : Steps r => n z.1)
      (fun z : Steps r => ⟨z.1, active z.1 z.2.val z.2.isLt⟩) 2 (.self _) (fun _ _ => rfl)
  exact (loop state test count (.const 0) size body).agree fun x => by
    by_cases hx : P x <;> simp [state,hx]

/-- Select a branch without running a program outside its domain. -/
theorem promisedLE (a : Program n v f) (b : Program n v g)
    (left : Program (fun y : {x // f x ≤ g x} => n y.val)
      (fun y => v y.val) (fun y => h y.val))
    (right : Program (fun y : {x // ¬ f x ≤ g x} => n y.val)
      (fun y => v y.val) (fun y => h y.val)) :
    Program n v h := by
  have hl := under (P := fun x => f x ≤ g x) (h := h) (a.chooseLE b (.const 1) (.const 0)) left
  have hr := under (P := fun x => ¬ f x ≤ g x) (h := h)
    ((a.chooseLE b (.const 0) (.const 1)).agree fun x => by
      by_cases hx : f x ≤ g x <;> simp [hx]) right
  exact (hl.add hr).agree fun x => by by_cases hx : f x ≤ g x <;> simp [hx]

end PolylogExtractors.Program

end

/-! ## Choosing the retained dimensions 70, 76 and 79 percent -/

section

namespace PolylogExtractors.Vary.LogCase

open Thick Tower
variable {u : Adviser} {v : Picker} (w : LogCase u v)

/-- Exponent ⌊0.79m⌋ defining the mass cutoff for marking heavy projection fibers. -/
abbrev mark := 79*w.job.m/100
/-- Minimum rank ⌊0.70m⌋ retained by the original right projection after decomposition. -/
abbrev kept := 70*w.job.m/100
/-- Minimum entropy ⌊0.76m⌋ retained by the left projection after conditioning. -/
abbrev first := 76*w.job.m/100

theorem many : 1000*w.job.s ≤ w.job.m := by
  have a := w.job.numeric.bits_out
  have b := w.job.key_range
  omega

theorem wide : 1000 ≤ w.job.m := by
  have a := w.many
  have b : 1 ≤ w.job.s := degree_pos _
  omega

theorem shape {r : ℕ} (hr : r ≤ w.p.R) :
    Shape w.i w.job.j w.job.l r w.t w.job.J w.job.h w.L
      (threshold u.c w.t 1 w.job.m) (exponent u.c w.t 1) (gapSize u.c w.t 1 w.job.m)
      w.first w.mark w.kept := by
  have ht := Nat.succ_le_succ hr
  have size : width r w.job.m ≤ w.t*1*w.job.m := by
    rw [width,Compression.count,mul_one]
    exact Nat.mul_le_mul_right _ ht
  have room := w.job.numeric.make_room w.job.bounds ht size
  rw [show w.job.D = 1 from rfl,mul_one] at room
  refine ⟨room,ht,w.job.bounds.one,w.job.bounds.initial,w.job.output_size,?_ ,?_,?_⟩
  · have a := w.job.height.1
    unfold first mark
    omega
  · have a := w.job.height.1
    have b := w.wide
    change w.job.h+(w.job.m/20+1)+w.kept ≤ w.mark
    unfold kept mark
    omega
  have a := gap_fits u.c w.t 1 w.job.m
  have b := w.wide
  change w.job.m+_ ≤ w.kept+w.first
  unfold kept first
  omega

end PolylogExtractors.Vary.LogCase

end

/-! ## Integral exponents for folded lists -/

section

namespace PolylogExtractors.Folded

open Tower

variable {n j l u b h k t c : ℕ}

/-- Both factors outside the power of two in the degree bound use at most
two binary log lengths plus two bits in total. -/
theorem Budget.of_exponents (hu : 0 < u) (hw : u ≤ deg j)
    (hb : deg j + b < u*l) (hm : l*deg j ≤ n)
    (ht : u + 2*Nat.clog 2 (2*n) + 2 ≤ t) : Budget n j l u b (2^t) := by
  refine ⟨hu,hw,hb,?_⟩
  let L := Nat.clog 2 (2*n)
  have hL : 2*n ≤ 2^L := Nat.le_pow_clog (by decide) _
  have hz : 0 < 2^L := Nat.pow_pos (by decide)
  have ha : u*l ≤ 2^L := by
    rw [mul_comm u]
    exact (Nat.mul_le_mul_left _ hw).trans (hm.trans (by omega))
  have hd : q (level n) ≤ 2^(L+2) := by
    have : 2*q (level n) ≤ 6*(n+1) := small _
    rw [pow_add]
    omega
  calc
    _ ≤ 2^L * 2^u * 2^(L+2) := Nat.mul_le_mul (Nat.mul_le_mul_right _ ha) hd
    _ = 2^(L+u+(L+2)) := by rw [← pow_add,← pow_add]
    _ ≤ 2^t := Nat.pow_le_pow_right (by decide) (by unfold L; omega)

/-- Drop the interpolation refinement on the exceptional mass and use a
whole number of bits saved in the denominator of the seed term. -/
theorem Budget.marked_bits (a : Budget n j l u b (2^t)) (hc : c+t ≤ deg j) (k : ℕ) :
    Readout.Marked (n := n) (project j l u) k b
      (1/(2:ℝ)^c + (2:ℝ)^(l*deg j)/2^k) := by
  intro μ p
  apply (a.marked k μ p).trans
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    push_cast
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hc
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) a.output) (by positivity)

/-- For `e = deg j`, use mark threshold `⌊79·l·e/100⌋` and Frobenius stride `⌊80e/100⌋`.
Allow `2^⌊81e/100⌋` marked indices. -/
theorem standard (he : 4000*Nat.clog 2 (2*n) ≤ deg j)
    (hl : 1000 ≤ l) (hm : l*deg j ≤ n) :
    Budget n j l (80*deg j/100) (79*(l*deg j)/100) (2^(81*deg j/100)) := by
  have ep := degree_pos j
  have hn := (Nat.mul_le_mul_right (deg j) hl).trans hm
  have hL : 0 < Nat.clog 2 (2*n) := by
    have ht := Nat.le_pow_clog (by decide : 1 < 2) (2*n)
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero] at ht
    omega
  apply Budget.of_exponents (by omega) (by omega) _ hm (by omega)
  have h₁ := Nat.mul_le_mul_right (deg j) hl
  have h₂ := Nat.mul_le_mul_left l (show 4000 ≤ deg j by omega)
  have h₃ := Nat.mul_le_mul_left l
    (show 80*deg j ≤ 100*(80*deg j/100)+99 by omega)
  rw [mul_comm (80*deg j/100)]
  rw [mul_comm l 4000] at h₂
  rw [mul_add,mul_left_comm l 80,mul_left_comm l 100,mul_comm l 99] at h₃
  omega

theorem standard_marked (he : 4000*Nat.clog 2 (2*n) ≤ deg j)
    (hl : 1000 ≤ l) (hm : l*deg j ≤ n) (k : ℕ) :
    Readout.Marked (n := n) (project j l (80*deg j/100)) k (79*(l*deg j)/100)
      (1/(2:ℝ)^(19*deg j/100) + (2:ℝ)^(l*deg j)/2^k) :=
  (standard he hl hm).marked_bits (by omega) k

theorem standard_program {X : Type} {N n j l : X → ℕ} {v : X → ℕ → ℕ}
    {s : (x : X) → Word (deg (j x))} {w : (x : X) → Word (n x)}
    (hn : Small N v n) (hj : Small N v (fun x => q (j x)))
    (hl : Small N v l) (hs : Program N v (fun x => number (s x)))
    (hw : Program N v (fun x => number (w x))) :
    Program N v (fun x =>
      number (project (j x) (l x) (80*deg (j x)/100) (s x) (w x))) :=
  program hn hj hl (((Small.const 80).mul hj.degree).div (.const 100)) hs hw

end PolylogExtractors.Folded

end

/-! ## Relabeling a folded projection preserves additivity -/

section

open Classical

namespace PolylogExtractors.Folded

open Finset Tower

variable {n j l u b h k l' u' b' : ℕ} {p : Word n → ℝ}

/-- View the folded output at a prescribed length, for example twice a field degree. -/
@[expose] def atLength {m : ℕ} (j l u : ℕ) (len : l*deg j = m)
    (s : Word (deg j)) (x : Word n) := Strip.relabel len (project j l u s x)

theorem atLength_add {m : ℕ} (j l u : ℕ) (len : l*deg j = m)
    (s : Word (deg j)) (x y : Word n) :
    atLength j l u len s (x+y) = atLength j l u len s x + atLength j l u len s y := by
  subst m
  exact project_add j l u s x y

end PolylogExtractors.Folded

end

/-! ## Folded labels at the exact product length -/

section

namespace PolylogExtractors.Vary.LogCase

open Tower Folded

variable {u : Adviser} {v : Picker} (w : LogCase u v)

/-- Number of complete s-bit rows in the m-bit folded projection. -/
abbrev rows := w.job.m / w.job.s
/-- Upper bound on the average mass of marked fibers under a uniform projection index. -/
abbrev ε : ℝ := 1/2^(19*w.job.s/100) + 2^w.job.m/2^w.p.k

theorem divides : w.rows*w.job.s = w.job.m := by
  have a := w.many
  change 1000*deg w.job.index ≤ deg w.i+deg w.i at a
  have b : deg w.job.index ≤ deg w.i := by omega
  have d : w.job.s ∣ deg w.i := by
    apply mul_dvd_mul_left
    apply pow_dvd_pow
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
    exact Nat.le_of_mul_le_mul_left b (by decide : 0 < 2)
  exact Nat.div_mul_cancel (dvd_add d d)

theorem many_rows : 1000 ≤ w.rows := by
  rw [rows,Nat.le_div_iff_mul_le (degree_pos _)]
  exact w.many

theorem projection : w.job.m ≤ w.p.n := by
  have a : 5*w.job.m ≤ 4*w.p.k := w.range.2
  have b := w.size
  omega

theorem standard_fit : 4000*Nat.clog 2 (2*w.p.n) ≤ w.job.s := by
  have b : scale w.p.n ≤ w.job.P := w.job.params.1
  have c := w.job.lower
  unfold scale at b
  omega

/-- Align the row boundaries with the two equal field blocks. -/
@[expose] def E : Word w.job.s → Word w.p.n → Word w.job.m :=
  atLength w.job.index w.rows (80*w.job.s/100) w.divides

theorem additive (u : Word w.job.s) (x y : Word w.p.n) :
    w.E u (x+y) = w.E u x + w.E u y :=
  atLength_add _ _ _ w.divides u x y

theorem marked : Readout.Marked w.E w.p.k w.mark w.ε := by
  suffices ∀ M (e : w.rows*w.job.s = M), M ≤ w.p.n →
      Readout.Marked (n := w.p.n) (atLength w.job.index w.rows (80*w.job.s/100) e)
        w.p.k (79*M/100) (1/(2:ℝ)^(19*w.job.s/100) + 2^M/2^w.p.k) from
    this w.job.m w.divides w.projection
  rintro _ rfl hm
  exact standard_marked w.standard_fit w.many_rows hm w.p.k

end PolylogExtractors.Vary.LogCase

end

/-! ## Select a folded projection, then use the named field product -/

section

namespace PolylogExtractors.Vary.LogCase

variable {u : Adviser} {v : Picker} (w : LogCase u v)

/-- Choose the s-bit index of a folded projection from the input itself. -/
@[expose] def σ : Word w.p.n → Word w.job.s := v.σ (v.shape w.p w.input)

/-- Feed the compressed projection and resulting polynomial name to the adviser. -/
@[expose] def eval : Word w.p.n → Word w.p.d :=
  Compression.output (l := w.job.l) w.i w.job.j w.σ w.E (u.G w.job.request)

end PolylogExtractors.Vary.LogCase

end

/-! ## A single finite program for all logarithmic-branch instances -/

section

namespace PolylogExtractors.Vary.LogCase

open Tower

theorem program {X : Type} {u : Adviser} {v : Picker}
    (w : X → LogCase u v) (z : (x : X) → Word (w x).p.n) :
    Program (fun x => (w x).p.n) (fun x => registers ((w x).p.args ++ [number (z x)]))
      (fun x => number ((w x).eval (z x))) := by
  let N := fun x => (w x).p.n
  let F := fun x => registers ((w x).p.args ++ [number (z x)])
  let req := fun x => (w x).job.request
  have b := Bounded.self N
  have hn : Small N F (fun x => (w x).p.n) := Small.reg 0 (fun _ => rfl) b
  have hk : Small N F (fun x => (w x).p.k) :=
    Small.reg 1 (fun _ => rfl) (b.of_le fun x => (w x).size)
  have ha : Small N F (fun x => (w x).p.a) :=
    Small.reg 2 (fun _ => rfl) (b.of_le fun x => (w x).job.params.2.1.trans (w x).job.fits)
  have hd : Small N F (fun x => (w x).p.d) :=
    Small.reg 3 (fun _ => rfl) (b.of_le fun x => (w x).job.params.2.2.trans (w x).job.fits)
  have ht : Small N F (fun x => (w x).p.R) :=
    Small.reg 4 (fun _ => rfl) (b.of_le fun x => (Nat.le_succ _).trans (w x).job.limit)
  have hz : Program N F (fun x => number (z x)) := Program.reg 6 (fun _ => rfl) (b.word z)
  have hs : Small N F (fun x => Tower.q (w x).job.index) :=
    ((Small.const v.B).mul ((hn.scale.add ha).add hd)).qLevel
  have hi : Small N F (fun x => Tower.q (w x).i) := (hk.div (.const 16)).qLevel
  have hr : Small N F (fun x => (w x).rows) := (hi.degree.add hi.degree).div hs.degree
  have hj : Small N F (fun x => Tower.q (w x).job.j) := ((Small.const 10).mul hs.degree).qLevel
  have hl := u.small req hn (ht.add (.const 1)) hj.degree hd
  have hσ : Program N F (fun x => number ((w x).σ (z x))) :=
    v.program (fun x => v.shape (w x).p (w x).input) z hn hs.degree hz
  have he : Program N F (fun x => number ((w x).E ((w x).σ (z x)) (z x))) :=
    (Folded.standard_program hn hs hr hσ hz).relabel (fun x => (w x).divides)
  have hw := Compression.program hi hl he
  have hname := Compression.name_program (x := z) hj hn hz hw
  exact u.program req hn (ht.add (.const 1)) hj.degree hd hw hname

end PolylogExtractors.Vary.LogCase

end
