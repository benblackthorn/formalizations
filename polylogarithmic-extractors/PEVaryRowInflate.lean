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
@[expose] def key (B : ℕ) (p : Seed) := level (10*deg (field B p))

structure Plan (u : Adviser) (B : ℕ) where
  p : Seed
  i : ℕ
  t : ℕ
  D : ℕ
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

abbrev Λ := scale w.p.n
abbrev P := precision w.p
abbrev m := deg w.i + deg w.i
abbrev index := field B w.p
abbrev s := deg w.index
abbrev j := key B w.p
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

@[expose] def request : Comparison.Cases := by
  have a := w.params
  have b := w.key_lower
  exact ⟨⟨w.p.n,w.t,w.b,w.p.d,w.input,w.count,a.1.trans (b.1.trans b.2.1),
    w.output,a.2.2.trans (b.1.trans b.2.1)⟩,w.limit⟩

abbrev l := u.l w.request
abbrev h := u.h w.request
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

structure Picker where
  c : ℕ
  C : ℕ
  pos : 1 ≤ C
  W : ℝ
  σ : (p : SelectorCases c) → Word p.val.n → Word p.val.s
  law : ∀ p, SelectorDomination C (σ p) ∧ MultiSelectorRank W (σ p)
  run : Program (fun z : (p : SelectorCases c) × Word p.val.n => z.1.val.n+z.1.val.s)
    (fun z => registers [z.1.val.n,z.1.val.s,number z.2]) (fun z => number (σ z.1 z.2))

theorem picker (a : JointProjectionSelector) : Nonempty Picker := by
  obtain ⟨c,C,_,hC,W,_,σ,law,run⟩ := a
  exact ⟨c,C,hC,W,σ,law,run⟩

namespace Picker
variable (v : Picker)

@[expose] def B := max (2^19) v.c
@[expose] def H := max 1 ⌈v.W⌉₊

theorem base : 2^19 ≤ v.B := le_max_left _ _
theorem scale_pos : 1 ≤ v.H := le_max_left _ _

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

@[expose] def logFee (u : Adviser) (v : Picker) :=
  5*overhead u.c (2^10*v.B)*(4096*v.H)^2 + v.C*8*v.B

theorem logFee_pos (u : Adviser) (v : Picker) : 1 ≤ logFee u v := by
  have h₁ := v.pos
  have h₂ := v.base
  have := Nat.mul_pos (Nat.mul_pos h₁ (by decide : 0 < 8))
    ((by decide : 0 < 2^19).trans_le h₂)
  unfold logFee
  omega

structure LogCase (u : Adviser) (v : Picker) where
  p : Seed
  input : 1 ≤ p.n
  output : 1 ≤ p.d
  size : p.k ≤ p.n
  entropy : logFee u v * p.price * (p.ρ + scale p.n^2)^2 ≤ p.k

namespace LogCase
variable {u : Adviser} {v : Picker} (w : LogCase u v)

abbrev t := w.p.R+1
abbrev i := level (w.p.k/16)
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
