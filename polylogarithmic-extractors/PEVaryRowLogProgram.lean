module

public import PEVaryRowInflate

public section
noncomputable section

/-! # The list alternative of the seed -/

section

namespace PolylogExtractors.Vary

open Tower

abbrev RateCases (A C : ℕ) :=
  {p : Seed // 1 ≤ p.n ∧ 1 ≤ p.a ∧ 1 ≤ p.d ∧ p.k ≤ p.n ∧ 1 ≤ p.k ∧
    C * p.price * (p.ρ + 1)^2 * p.n^A ≤ p.k * p.k^A}

@[expose] def WithRows (A C : ℕ) : Prop :=
  ∃ G : (p : RateCases A C) → Word p.val.n → Word p.val.d,
    (∀ p : RateCases A C, p.val.joint (G p)) ∧
    Program (fun z : (p : RateCases A C) × Word p.val.n => z.1.val.n)
      (fun z => registers (z.1.val.args ++ [number z.2])) (fun z => number (G z.1 z.2))

structure Wide (u : Adviser) where
  p : Seed
  input : 1 ≤ p.n
  output : 1 ≤ p.d
  size : p.k ≤ p.n
  pos : 1 ≤ p.k
  i : ℕ
  L : ℕ
  rows : 1 ≤ L
  D : ℕ
  slope : 1 ≤ D
  width : p.n ≤ D * (deg i+deg i)
  ratio : p.n ≤ D * p.k
  paid : budget u.c (2^10*2^19) (precision p) (L*(p.R+1)) D (4096*(p.ρ+1)) ≤
    min p.k (deg i+deg i)

namespace Wide
variable {u : Adviser} (w : Wide u)

abbrev t := w.L*(w.p.R+1)
abbrev m := deg w.i+deg w.i
theorem count : 1 ≤ w.t := Nat.mul_pos w.rows (Nat.succ_pos _)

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

abbrev mark := 79*w.job.m/100
abbrev kept := 70*w.job.m/100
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

/-- Mark at 79 percent of the output length. Keep 80 percent of the
Frobenius positions and allow 2^floor(81e/100) marked indices. -/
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

/-! ## The two projection lengths and the mark budget at an edge -/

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

abbrev rows := w.job.m / w.job.s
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

@[expose] def σ : Word w.p.n → Word w.job.s := v.σ (v.shape w.p w.input)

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
