module

public import Cyc22EraseLiveNormalized
public import Cyc22EraseSplitStripe
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
open scoped BigOperators Classical
open Split (layer in_layer tag component shortWave)
open Split.Dyad (chi chi_add)
open Split.Trace (stripe)

variable {q : ℂ} {R C : Finset G} {h w : G → ℂ}

theorem chi_zero (q : ℂ) : chi q 0 = 1 := by
  change (q^12)^0 = 1
  exact pow_zero _

theorem real_wave (q : ℂ) (x : G → ℂ) (i : G) : fwd q x i = wave q x i := by
  simp [fwd, wave, phase, coeff]

theorem at_false (q : ℂ) (x : G → ℂ) (k : K11) :
    stripe q x true false k = wave q x (tag false k) := by
  simp [stripe, Split.digit, real_wave]

theorem missing_row (r : PivotRows R) : layer Rᶜ false = insert 1 (rowKeys R) := by
  ext k
  erw [in_layer, Finset.mem_compl, ← in_layer, (row_rule r k).2, not_not, Finset.mem_insert]
  exact Iff.rfl

theorem hole_misses (c : Columns C) {k : K11} (gap : k ∈ holes C) :
    k ∉ layer C true := by
  intro true_hit
  have both : k ∈ Split.paired C := by rw [c.2, ← c.1]; exact true_hit
  erw [Split.paired, Split.vacant, Finset.mem_inter] at both
  exact (Finset.mem_compl.mp gap) both.1

theorem entry_ne (c : Columns C) (line : Lines q R C h w) :
    component w true 0 ≠ 0 := by
  apply (line.2.1 _).mpr
  rw [← in_layer, c.1]
  decide

theorem short_response (hq : IsPrimitiveRoot q 22) (r : PivotRows R) (c : Columns C)
    (line : Lines q R C h w) (j : K11) :
    shortWave q (component w true) j = (1 - chi q j) * component w true 0 := by
  have mem := Split.present (A := R) line.2.1 line.2.2.2
  have off : ∀ k : K11, k ≠ 0 → k ≠ 1 → component w true k = 0 := by
    intro k a b
    apply Split.on_bit mem true k
    erw [c.1, Finset.mem_insert, Finset.mem_singleton]
    exact fun e => e.elim a b
  let p : Split.Trace.Probe q R C true 0 1 :=
    ⟨w,mem,by decide,off,Or.inl (entry_ne c line)⟩
  have eqn (k : K11) : shortWave q (component w true) k =
      chi q (k*0) * component w true 0 + chi q (k*1) * component w true 1 :=
    p.row hq k
  have key : 0 ∈ Split.vacant R := by
    change 0 ∈ Split.paired R
    rw [r.1, Finset.mem_singleton]
  have z := Split.empty_key hq mem true 0 key
  erw [eqn (0:K11)] at z
  simp only [zero_mul,chi_zero,one_mul] at z
  have anti : component w true 1 = -component w true 0 := by
    calc
      _ = (component w true 0 + component w true 1) - component w true 0 := by ring
      _ = _ := by rw [z, zero_sub]
  rw [eqn, mul_zero, mul_one, chi_zero, anti]
  ring

theorem weight (hq : IsPrimitiveRoot q 22) (k y : K11) (z : ℂ) :
    chi q y * (chi q (-(y*k)) * z) = chi q ((1-k)*y) * z := by
  rw [← mul_assoc, ← chi_add hq, show y + -(y*k) = (1-k)*y by ring]

/-- Character sum with factors one minus the character of each selected key. -/
@[expose] def flux (q : ℂ) (M : Finset K11) (y : K11) : ℂ :=
  ∑ k ∈ M, chi q ((1-k)*y) * (1-chi q k)

theorem at_hole (hq : IsPrimitiveRoot q 22) (r : PivotRows R) (c : Columns C)
    (line : Lines q R C h w) {y : K11} (gap : y ∈ holes C) :
    wave q w (tag false 1) + 2 * component w true 0 * flux q (rowKeys R) y = 0 := by
  have mem := Split.present (A := R) line.2.1 line.2.2.2
  have z := Split.on_bit mem true y (hole_misses c gap)
  have off : 1 ∉ rowKeys R := fun t =>
    ((crossed r 1).2.mpr rfl).2 (Finset.mem_erase.mp t).2
  have eqn := Split.Trace.stripe_sum hq mem true false y (Finset.mem_compl.mp gap)
  erw [z, mul_zero, missing_row r, Finset.sum_insert off] at eqn
  calc
    _ = chi q y * (chi q (-(y*1)) * stripe q w true false 1) +
        chi q y * (∑ k ∈ rowKeys R, chi q (-(y*k)) * stripe q w true false k) := by
          apply congrArg₂ (· + ·)
          · rw [weight hq, sub_self, zero_mul, chi_zero, one_mul, at_false]
            rfl
          · rw [flux, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro k hk
            have kbit : tag true k ∈ R :=
              (in_layer _ _ _).mp (Finset.mem_erase.mp hk).2
            erw [weight hq, Split.Trace.stripe_pair hq mem true false k kbit,
              short_response hq r c line]
            ring
    _ = 0 := by rw [← mul_add, eqn, mul_zero]

theorem right_filter (hq : IsPrimitiveRoot q 22) (r : PivotRows R) (c : Columns C)
    (line : Lines q R C h w) {l m : K11} (hl : l ∈ holes C) (hm : m ∈ holes C) :
    flux q (rowKeys R) l = flux q (rowKeys R) m ∧
    flux q (rowKeys R) l ≠ 0 ∧
    flux q (rowKeys R) l + (1 - chi q 1) ≠ 0 := by
  have el := at_hole hq r c line hl
  have em := at_hole hq r c line hm
  obtain ⟨left,right⟩ := (crossed r 1).2.mpr rfl
  have nf : wave q w (tag false 1) ≠ 0 :=
    (line.2.2.2 _).mpr (Finset.mem_compl.mpr
      (fun hit => left ((in_layer R false 1).mpr hit)))
  have nt : wave q w (tag true 1) ≠ 0 :=
    (line.2.2.2 _).mpr (Finset.mem_compl.mpr
      (fun hit => right ((in_layer R true 1).mpr hit)))
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) (entry_ne c line))
    exact add_left_cancel (el.trans em.symm)
  · intro killed
    rw [killed, mul_zero, add_zero] at el
    exact nf el
  · have ff := Split.physical_split hq w false 1
    have tt := Split.physical_split hq w true 1
    erw [real_wave, short_response hq r c line] at ff tt
    have f : wave q w (tag false 1) = shortWave q (component w false) 1 +
        1 * ((1 - chi q 1) * component w true 0) := ff
    have t : wave q w (tag true 1) = shortWave q (component w false) 1 +
        -1 * ((1 - chi q 1) * component w true 0) := tt
    have test : wave q w (tag true 1) +
        2 * component w true 0 * (flux q (rowKeys R) l + (1 - chi q 1)) = 0 := by
      calc
        _ = wave q w (tag false 1) + 2 * component w true 0 * flux q (rowKeys R) l := by
          rw [t, f]; ring
        _ = 0 := el
    intro killed
    rw [killed, mul_zero, add_zero] at test
    exact nt test

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
end
