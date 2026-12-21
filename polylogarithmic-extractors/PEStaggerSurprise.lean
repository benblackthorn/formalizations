module

public import ADNoise
public import PEStaggerLong

public section
noncomputable section

/-! # Uniform computation of the array widths -/

section

namespace PolylogExtractors.Stagger

variable {X : Type} {n v j : X → ℕ} {f : X → ℕ → ℕ}

/-- Only computed counters are needed, even away from the long branch. -/
structure Inputs (n : X → ℕ) (f : X → ℕ → ℕ) (v j : X → ℕ) : Prop where
  prec : Small n f v
  out : Small n f j

namespace Inputs

variable (a : Inputs n f v j)
include a

theorem row : Small n f (fun x => rowCount (v x)) := (Small.const (2^40)).mul a.prec

theorem count : Small n f (fun x => columns (v x) (j x)) :=
  (a.out.div (a.row.mul (.const 128))).add (.const 1)

theorem offset : Small n f (fun x => offsetBits (v x) (j x)) :=
  (a.count.clog (by decide : 1 < 2)).sub (.const 13)

theorem span : Small n f (fun x => 2^offsetBits (v x) (j x)) :=
  ⟨a.offset.shift,(a.count.roundUp (by decide : 1 < 2)).b.of_le fun x =>
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)⟩

theorem size : Small n f (fun x => cells (v x) (j x)) :=
  a.row.mul ((a.count.add ((Small.const 4096).mul a.span)).mul (.const 512))

theorem field : Small n f (fun x => Tower.q (fieldIndex (v x))) :=
  ((Small.const (2^71)).mul a.prec).qLevel

theorem stride : Small n f (fun x => foldStride (v x)) :=
  a.field.degree.sub ((Small.const 16).mul a.prec)

theorem folds : Small n f (fun x => foldCount (v x) (j x)) :=
  (a.size.div a.field.degree).add (.const 1)

end Inputs
end PolylogExtractors.Stagger

end

/-! ## A uniform register program for the entire long read -/

section

namespace PolylogExtractors.Stagger

variable {X : Type} {m n v j : X → ℕ} {f : X → ℕ → ℕ} {pick : Picker travel}

theorem Inputs.walk (a : Inputs m f v j) : Small m f (fun x => walkBits (v x) (j x)) :=
  (a.offset.mul (.const 3)).add (a.row.mul (.const (2^60*5)))

theorem Inputs.bits (a : Inputs m f v j) : Small m f (fun x => nextBits (v x) (j x)) :=
  tableBits_small a.row a.walk

theorem Inputs.total (a : Inputs m f v j) : Small m f (fun x => longBits (v x) (j x)) :=
  a.field.degree.add a.bits

theorem folded_program (a : Inputs m f v j) (hn : Small m f n)
    {s : (x : X) → Word (fieldBits (v x))} {w : (x : X) → Word (n x)}
    (hs : Program m f (fun x => number (s x))) (hw : Program m f (fun x => number (w x))) :
    Program m f (fun x => number (folded (n x) (v x) (j x) (s x) (w x))) :=
  (Folded.program (j := fun x => fieldIndex (v x)) (s := s) (w := w)
    hn a.field a.folds a.stride hs hw).extract a.size (.const 0)

theorem stagger_program (a : Inputs m f v j) (h : ComputesOffsets pick)
    {s : (x : X) → Word (nextBits (v x) (j x))}
    {w : (x : X) → Word (cells (v x) (j x))}
    (hs : Program m f (fun x => number (s x))) (hw : Program m f (fun x => number (w x))) :
    Program m f (fun x => number (stagger pick (v x) (j x) (s x) (w x))) :=
  tableRead_program h a.row a.offset a.span a.count a.walk (u := s) (w := w) hs hw

theorem long_runs (h : ComputesOffsets pick) : Runs (longRead pick) := by
  intro Y o d b l g s w hd hb hl hs hw
  let a : Inputs o g b l := ⟨hb,hl⟩
  let z := fun x => window (longBits (b x) (l x)) 0 (s x)
  let u := fun x => window (fieldBits (b x)) 0 (z x)
  let t := fun x => window (nextBits (b x) (l x)) (fieldBits (b x)) (z x)
  let y := fun x => folded (d x) (b x) (l x) (u x) (w x)
  have hz : Program o g (fun x => number (z x)) := hs.extract a.total (.const 0)
  have hu : Program o g (fun x => number (u x)) := hz.extract a.field.degree (.const 0)
  have ht : Program o g (fun x => number (t x)) := hz.extract a.bits a.field.degree
  have hy : Program o g (fun x => number (y x)) := folded_program a hd (s := u) (w := w) hu hw
  exact (stagger_program a h (s := t) (w := y) ht hy).extract hl (.const 0)

end PolylogExtractors.Stagger

end

/-! ## Capacity of the table and the field -/

section

namespace PolylogExtractors.Stagger.Range
open Tower

variable {n v j k : ℕ} (h : Range n v j k)
include h

theorem offset_range : 36 ≤ offsetBits v j ∧ offsetBits v j ≤ v := by
  have a := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr h.column_many
  have c := Nat.clog_mono_right 2 (show columns v j ≤ 2*n by have := h.column_cap; omega)
  have d := h.width
  unfold scale at d
  unfold offsetBits
  omega

theorem coarse_span : 4096*2^offsetBits v j ≤ columns v j ∧
    columns v j ≤ 2*(4096*2^offsetBits v j) := by
  have a := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr h.column_many
  have e : 2^Nat.clog 2 (columns v j) = 2*(4096*2^offsetBits v j) := by
    rw [← mul_assoc, show 2*4096 = 2^13 by decide, ← pow_add]
    congr 1
    unfold offsetBits
    omega
  refine ⟨?_,(Nat.le_pow_clog (by decide : 1 < 2) _).trans_eq e⟩
  have b := Nat.pow_lt_of_lt_clog
    (show 12+offsetBits v j < Nat.clog 2 (columns v j) by unfold offsetBits; omega)
  rw [pow_add] at b
  exact b.le

theorem cell_bounds : 4*j ≤ cells v j ∧ cells v j ≤ 8*j+8*(rowCount v*128) := by
  have c := h.column_width
  have u := Nat.mul_le_mul_left (rowCount v)
    (Nat.mul_le_mul_right 512 h.coarse_span.1)
  have a : cells v j = 4*(columns v j * (rowCount v*128)) +
      rowCount v * (4096*2^offsetBits v j*512) := by
    unfold cells volume
    ring
  rw [show rowCount v*(columns v j*512) = 4*(columns v j*(rowCount v*128)) by ring] at u
  omega

theorem field_range : 2^72*v ≤ fieldBits v ∧ fieldBits v ≤ 2^74*v := by
  have h0 := h.vpos
  have h1 := large (2^71*v)
  have h2 := small (2^71*v)
  unfold fieldBits fieldIndex
  omega

theorem count_bounds : cells v j ≤ foldCount v j * fieldBits v ∧
    foldCount v j * fieldBits v ≤ cells v j + fieldBits v := by
  have e : 0 < fieldBits v := lt_of_lt_of_le (Nat.mul_pos (by decide) h.vpos) h.field_range.1
  have a := Nat.div_add_mod (cells v j) (fieldBits v)
  have b := Nat.mod_lt (cells v j) e
  rw [foldCount, Nat.succ_mul, mul_comm (cells v j / _)]
  omega

end PolylogExtractors.Stagger.Range

end

/-! ## Seed and error accounting on the long branch -/

section

namespace PolylogExtractors.Stagger
open Tower

/-- Statistical cost of the joint column test. -/
@[expose] def columnError (v j : ℕ) : ℝ :=
  columns v j * (1/2^(256*v) + 2*(1/2^(256*v)))

namespace Range

variable {n v j k : ℕ} (h : Range n v j k)
include h

theorem seed_cap : longBits v j ≤ seed v := by
  have := h.offset_range.2
  have := h.field_range.2
  have := h.precision
  have hh := small (rowCount v*512)
  unfold longBits nextBits tableBits hashBits walkBits travel seed
  unfold rowCount at hh ⊢
  omega

theorem projection_error :
    2*(2/(2:ℝ)^(10*v)) ≤ 1/(2:ℝ)^(v+1) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, show (2:ℝ)*2 = 2^2 by norm_num, ← pow_add]
  have := h.precision
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem column_error : columnError v j ≤ 1/2^(v+1) := by
  have c : (columns v j:ℝ) ≤ 2^v := by
    exact_mod_cast h.column_cap.trans (size_of_scale h.width)
  calc
    _ = (columns v j:ℝ)*3/2^(256*v) := by unfold columnError; ring
    _ ≤ ((2:ℝ)^v*2^2)/2^(256*v) := by gcongr; norm_num
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, ← pow_add]
      have := h.precision
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem total_error : columnError v j + 2*(2/(2:ℝ)^(10*v)) ≤ 1/2^v :=
  (add_le_add h.column_error h.projection_error).trans_eq (by rw [pow_succ]; ring)

end Range
end PolylogExtractors.Stagger

end

/-! ## Conditional surprise and a compensated likelihood comparison -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical

variable {Ω α β γ : Type} [Fintype Ω]

/-- A finite expectation, always under the specified law. -/
@[expose] def mean (p : Law Ω) (f : Ω → ℝ) := ∑ x, p.mass x * f x

theorem mean_const (p : Law Ω) (c : ℝ) : mean p (fun _ => c) = c := by
  rw [mean, ← sum_mul, p.total, one_mul]

theorem mean_mono {p : Law Ω} {f g : Ω → ℝ}
    (h : ∀ x, 0 < p.mass x → f x ≤ g x) : mean p f ≤ mean p g := by
  refine sum_le_sum fun x _ => ?_
  rcases (p.nonneg x).eq_or_lt with h0|h0
  · simp [← h0]
  exact mul_le_mul_of_nonneg_left (h x h0) h0.le

theorem mean_congr {p : Law Ω} {f g : Ω → ℝ}
    (h : ∀ x, 0 < p.mass x → f x = g x) : mean p f = mean p g :=
  le_antisymm (mean_mono fun x hx => (h x hx).le) (mean_mono fun x hx => (h x hx).ge)

theorem mean_add (p : Law Ω) (f g : Ω → ℝ) :
    mean p (fun x => f x + g x) = mean p f + mean p g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_sub (p : Law Ω) (f g : Ω → ℝ) :
    mean p (fun x => f x - g x) = mean p f - mean p g := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_scale (p : Law Ω) (c : ℝ) (f : Ω → ℝ) :
    mean p (fun x => c * f x) = c * mean p f := by
  rw [mean, mean, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mean_sum {ι : Type} (p : Law Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    mean p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean p (f i) := by
  simp only [mean, mul_sum]
  rw [sum_comm]

/-- Conditional entropy H(X | W). -/
@[expose] def givenH (p : Law Ω) (X : Ω → α) (W : Ω → β) :=
  ent p (fun x => (X x,W x)) - ent p W

/-- Conditional mass of the realized value. -/
@[expose] def prob (p : Law Ω) (X : Ω → α) (W : Ω → β) (x : Ω) :=
  atom p (fun y => (X y,W y)) x / atom p W x

/-- Conditional surprise of the realized value. -/
@[expose] def surprise (p : Law Ω) (X : Ω → α) (W : Ω → β) (x : Ω) :=
  -bits (prob p X W x)

variable (p : Law Ω) (X : Ω → α) (W : Ω → β)

theorem prob_pos {x : Ω} (h : 0 < p.mass x) : 0 < prob p X W x :=
  div_pos (atom_pos p _ h) (atom_pos p _ h)

theorem prob_le_one (x : Ω) : prob p X W x ≤ 1 :=
  div_le_one_of_le₀ (atom_mono_supp p _ _ x fun _ _ e => congrArg Prod.snd e)
    (atom_nonneg p W x)

theorem surprise_nonneg {x : Ω} (h : 0 < p.mass x) : 0 ≤ surprise p X W x :=
  neg_nonneg.mpr (bits_nonpos (prob_pos p X W h).le (prob_le_one p X W x))

theorem surprise_eq {x : Ω} (h : 0 < p.mass x) :
    surprise p X W x = bits (atom p W x) - bits (atom p (fun y => (X y,W y)) x) := by
  rw [surprise, prob, bits_div (atom_pos p _ h) (atom_pos p _ h), neg_sub]

theorem mean_surprise : mean p (surprise p X W) = givenH p X W := by
  rw [mean_congr (p := p) (fun _ h => surprise_eq p X W h), mean_sub]
  rw [mean, mean, givenH, ent_eq_atom, ent_eq_atom, neg_sub_neg]

theorem prob_congr {x y : Ω} (hx : X x = X y) (hw : W x = W y) :
    prob p X W x = prob p X W y := by
  rw [prob, prob, atom_eq_of_eq p _ (Prod.ext hx hw), atom_eq_of_eq p W hw]

/-- Charge when the predicted mass divided by the true mass equals r. -/
@[expose] def penalty (r : ℝ) := max 0 ((r-1) / Real.log 2 - bits r)

theorem penalty_nonneg (r : ℝ) : 0 ≤ penalty r := le_max_left _ _

theorem penalty_eq {r : ℝ} (hr : 0 < r) :
    penalty r = (r-1) / Real.log 2 - bits r :=
  max_eq_right (sub_nonneg.mpr (bits_le_sub_one hr))

private theorem inv_log_bound : (1:ℝ) ≤ 1 / Real.log 2 ∧ 1 / Real.log 2 ≤ 2 := by
  have h := bits_le_sub_one (show (0:ℝ) < 2 by norm_num)
  rw [bits_two, show (2:ℝ)-1=1 by norm_num] at h
  have d := bits_le_sub_one (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [bits_inv, bits_two, div_eq_mul_one_div] at d
  rw [show (2:ℝ)⁻¹ - 1 = -(1/2) by norm_num] at d
  constructor
  · exact h
  · linarith

/-- A charge less than one changes surprise by at most four bits. -/
theorem penalty_controls {r : ℝ} (hr : 0 < r) (h : penalty r < 1) :
    |bits r| ≤ 4 := by
  rw [penalty_eq hr, div_eq_mul_one_div] at h
  have ⟨lo,hi⟩ := inv_log_bound
  have h1 := mul_le_mul_of_nonneg_left lo hr.le
  have d := bits_le_sub_one (half_pos hr)
  rw [bits_div hr (by norm_num), bits_two, div_eq_mul_one_div] at d
  rw [abs_le]
  constructor
  · linarith only [h, hr, h1, hi]
  · have h2 : r ≤ 2^4 := by linarith only [h, d, h1]
    exact (bits_le_bits hr h2).trans (by rw [bits_two_pow]; norm_num)

end PolylogExtractors.Stagger.Info

end
