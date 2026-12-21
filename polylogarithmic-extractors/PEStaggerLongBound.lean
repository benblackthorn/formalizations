module

public import PEStaggerTelescope

public section
noncomputable section

open PolylogExtractors.Compression renaming ind → flag
open PolylogExtractors.Cuts renaming State → LowPart

/-! # Reusing the same seed across all staggered columns -/

section

namespace PolylogExtractors.Stagger.Hybrid
open ApproximateDuality Info
open Classical

variable {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β] {s h M k : ℕ}
  (p : Law Ω) (Y : Fin M → Ω → α) (B : Ω → β) {E : Word s → α → Word h}
  (T : β → Word s → Word (M*h) → ℝ) {δ ε : ℝ}

omit [Fintype Ω] [Fintype α] [Fintype β] in
theorem endpoints (E : Word s → α → Word h) (x : Ω) :
    stage Y B E T M x - stage Y B E T 0 x =
      avg fun r => T (B x) r (Strip.pack fun j => E r (Y j x)) - avg (T (B x) r) := by
  rw [stage, stage, ← Avg.sub]
  refine Avg.cong fun r => ?_
  simp only [Fin.isLt, ite_true, Nat.not_lt_zero, ite_false, Avg.const]
  exact congrArg (fun y => T (B x) r (Strip.pack fun j => E r (Y j x)) - y)
    (Avg.reindex (Walk.splitWords M h).symm (T (B x) r))

theorem bound (hd : 0 ≤ δ) (he : Tested E k δ)
    (hT : ∀ b r z, 0 ≤ T b r z ∧ T b r z ≤ 1)
    (hp : ∀ t, mean p (fun x => flag (1/2^(k+1) < prob p (Y t) (past Y B t) x)) ≤ ε) :
    mean p (fun x => avg fun r =>
      T (B x) r (Strip.pack fun j => E r (Y j x)) - avg (T (B x) r)) ≤ M*(δ+2*ε) := by
  simp_rw [← endpoints Y B T E]
  rw [mean_sub]
  exact telescope p Y B T hd he hT hp M le_rfl

end PolylogExtractors.Stagger.Hybrid

end

section

namespace PolylogExtractors.Stagger
open Readout Tower

theorem hashColumn_tested {r b : ℕ} (hr : 0 < r) (hb : b ≤ r) :
    Tested (hashColumn r) (160*r) (1/2^b) := by
  have hp : r*512 ≤ 2^(r+9) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := r)).le
  have h : Sound (leaf (m := r*512) (level (r*512)) (r*128)) (160*r) (1/(2:ℝ)^b) :=
    leaf_sound_of_lengths (by omega) (le_trans (by omega) (large (r*512))) hp
  exact tested_map (tested_of_sound h) Strip.pack Strip.inj

end PolylogExtractors.Stagger

end

section

namespace PolylogExtractors.Stagger
open Info ApproximateDuality
open Classical

variable {r l M d k b : ℕ} (pick : Word d → Fin r → LowPart l)

theorem tableRead_tested (hr : 0 < r) (hl : 36 ≤ l)
    (hm : M ≤ 2*(4096*2^l)) (pick_ok : SparseSampler pick b)
    (hB : (b:ℝ) ≤ allowance r) (hb : b ≤ r)
    (hK : (volume r l M:ℝ) - k ≤ shortfall r l M) :
    Tested (tableRead M pick) k (M*(1/2^b + 2*(1/2^b))) := by
  intro q hq U hU
  rw [tableTest_eq]
  let a := tableDraw M pick
  have t : ∀ z u w, 0 ≤ tableTest U z u w ∧ tableTest U z u w ≤ 1 :=
    fun z u => hU _
  refine Hybrid.bound (original d q) a.column a.allStarts (tableTest U)
    (ε := 1/2^b) (by positivity) (hashColumn_tested hr hb) t ?_
  intro j
  exact heavy_probability pick q hr hl hm pick_ok hB hK hq.2.2 (j := 160*r+1) (by omega) j

end PolylogExtractors.Stagger

end

/-! ## Projection and hybrid estimates for the complete long read -/

section

namespace PolylogExtractors.Stagger

theorem threshold_loss (v j : ℕ) :
    (cells v j:ℝ) - threshold v j ≤ shortfall (rowCount v) (offsetBits v j) (columns v j) := by
  change (cells v j:ℝ) - threshold v j ≤ (cells v j:ℝ) / 2^64
  have e := Nat.div_le_self (cells v j) (2^64)
  rw [threshold, Nat.cast_sub e, sub_sub_cancel, le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (cells v j) (2^64)

theorem allowance_paid (v : ℕ) : ((256*v:ℕ):ℝ) ≤ allowance (rowCount v) := by
  unfold allowance rowCount
  push_cast
  exact le_of_eq (by ring)

end PolylogExtractors.Stagger

end

/-! ## The table read at the actual width and precision -/

section

namespace PolylogExtractors.Stagger

variable {pick : Picker travel}

theorem stagger_tested (g : GoodOffsets pick) {n v j k : ℕ} (h : Range n v j k) :
    Tested (stagger pick v j) (threshold v j) (columnError v j) := by
  have hr : 256*v ≤ rowCount v := by unfold rowCount; omega
  have e := tableRead_tested _ h.rpos h.offset_range.1 h.coarse_span.2
    (g _ v h.offset_range.1 h.vpos) (allowance_paid v) hr (threshold_loss v j)
  exact tested_map e (unpackTable _ _ _) (unpackTable_inj _ _ _)

end PolylogExtractors.Stagger

end

/-! ## Folded interpolation loss, including the unused suffix -/

section

namespace PolylogExtractors.Stagger.Range

variable {n v j k : ℕ} (h : Range n v j k)
include h

theorem stride_pos : 0 < foldStride v := by
  unfold foldStride
  have := h.field_range.1
  have := h.vpos
  omega

theorem interpolation_exponent : foldStride v * foldCount v j + 10*v ≤ k := by
  have a : foldStride v * foldCount v j ≤ foldCount v j * fieldBits v := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have b := h.cell_bounds.2
  unfold rowCount at b
  have := h.long
  have := h.count_bounds.2
  have := h.field_range.2
  have := h.cap
  omega

theorem stride_loss : fieldBits v * foldCount v j =
    foldStride v * foldCount v j + 16*v*foldCount v j := by
  rw [← add_mul, foldStride, Nat.sub_add_cancel]
  have := h.field_range.1
  omega

theorem lost_bits : fieldBits v + (threshold v j + 1 +
    (foldCount v j * fieldBits v - cells v j)) < foldStride v * foldCount v j := by
  have r := h.field_range
  have a := Nat.mul_le_mul_right (foldCount v j) r.1
  rw [mul_assoc (2^72)] at a
  have b := h.stride_loss
  rw [mul_assoc 16] at b
  have c := h.count_bounds
  rw [mul_comm (foldCount v j)] at c ⊢
  have := h.cell_bounds.1
  have := h.vpos
  have := h.long
  unfold threshold
  omega

end PolylogExtractors.Stagger.Range

end

/-! ## Strong folded projection at the table's required entropy threshold -/

section

namespace PolylogExtractors.Stagger.Range
open Tower

variable {n v j k : ℕ} (h : Range n v j k)
include h

theorem degree_cap : 2^(10*v)*(foldStride v * foldCount v j * 2^foldStride v * q (level n)) ≤
    2^fieldBits v := by
  have a : foldStride v * foldCount v j ≤ 2^v :=
    le_trans (by have := h.interpolation_exponent; have := h.dim; omega)
      (size_of_scale h.width)
  have b : q (level n) ≤ 2^(v+3) := by
    have c := Small.ceiling (by decide : 1 < 3) n
    change 3^Nat.clog 3 n ≤ _
    rw [pow_add]
    have := size_of_scale h.width
    have : 0 < 2^v := pow_pos (by decide) _
    omega
  calc
    _ ≤ 2^(10*v)*(2^v*2^foldStride v*2^(v+3)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ a) b)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add, ← pow_add]
      have := h.stride_pos
      have := h.precision
      unfold foldStride at *
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem projection :
    Readout.Marked (n := n) (condense (fieldIndex v) (foldCount v j) (foldStride v) (cells v j))
      k (threshold v j+1) (2/(2:ℝ)^(10*v)) :=
  condense_marked h.count_bounds.1
    ⟨h.stride_pos,Nat.sub_le _ _,h.lost_bits,le_rfl⟩ h.degree_cap h.interpolation_exponent

end PolylogExtractors.Stagger.Range

end

/-! ## Reading after a projection with a small marked mass -/

section

namespace PolylogExtractors.Stagger
open Finset ApproximateDuality Info
open Classical

variable {n m s j b : ℕ} {δ : ℝ}
  (E : Word s → Word m → Word j)

theorem avg_mean {Ω I : Type} [Fintype Ω] [Fintype I] (p : Law Ω) (f : I → Ω → ℝ) :
    mean p (fun x => avg fun r => f r x) = avg fun r => mean p (f r) := by
  simp only [mean, Avg.sum, Avg.cmul]

theorem image_test (p : Law (Word n)) (g : Word n → Word m)
    (h : Tested E b δ) (hd : 0 ≤ δ)
    (T : Word s → Word j → ℝ) (hT : ∀ r z, 0 ≤ T r z ∧ T r z ≤ 1) :
    mean p (fun x => test E T (g x)) ≤ δ+2*∑ x, p.mass x *
      (if 1/(2:ℝ)^(b+1) < (∑ y, if g y = g x then p.mass y else 0) then 1 else 0) := by
  rw [mean_map]
  refine (trim _ hd _ (test_le E T hT) (fun q hq => h q hq T hT)).trans ?_
  rw [← mean_map]
  have e (x : Word n) : (p.map g).mass (g x) = ∑ y, if g y = g x then p.mass y else 0 := by
    change pmass p.mass g _ = _
    refine sum_congr rfl fun y _ => ?_
    by_cases he : g y = g x <;> simp only [he,ite_true,ite_false]
  simp only [mean, flag, e]
  exact le_rfl

end PolylogExtractors.Stagger

end

/-! ## Passing a linear read through a projection -/

section

namespace PolylogExtractors.Stagger
open Finset ApproximateDuality Info
open Classical

variable {n m s e j b k : ℕ} {δ ε : ℝ}
  (P : Word e → Word n → Word m) (E : Word s → Word m → Word j)

theorem composed_sound (hm : Readout.Marked P k (b+1) ε)
    (h : Tested E b δ) (hd : 0 ≤ δ) : Readout.Sound (composed P E) k (δ+2*ε) := by
  apply sound_of_tested
  intro p hp T hT
  unfold test
  rw [avg_mean, ← Grid.append_avg]
  simp only [composed, Lengths.appended, Readout.window_append_right]
  have hp' := hm p.mass hp
  rw [Bit.fair_avg] at hp'
  have hi := fun z => image_test E p (P z) h hd (fun r => T (Fin.append z r))
    (fun r => hT (Fin.append z r))
  simp only [test, avg_mean] at hi
  apply (Avg.mono hi).trans
  rw [Avg.add, Avg.const, Avg.cmul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp' (by norm_num))

end PolylogExtractors.Stagger

end

/-! ## Projection and hybrid estimates for the complete long read -/

section

namespace PolylogExtractors.Stagger

variable {pick : Picker travel}

theorem long_accurate (g : GoodOffsets pick) :
    Accurate (longRead pick) (fun v j => 2^144*v < j) := by
  intro n v j k hv hk hn hj
  let h : Range n v j k := ⟨hv,hj,(le_max_left _ _).trans hk,hn⟩
  have e := composed_sound (folded n v j) (stagger pick v j)
    h.projection (stagger_tested g h) (by unfold columnError; positivity)
  exact Readout.trim_sound (e.mono le_rfl h.total_error) h.seed_cap h.column_width.1.le

end PolylogExtractors.Stagger

end
