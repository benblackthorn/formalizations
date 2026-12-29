module

public import Cyc22EraseFlatShift

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo.Flat
open scoped BigOperators Classical
open Split (tag layer in_layer shortWave component)
open Split.Dyad (chi chi_add)

variable {q : ℂ} {R C : Finset G} {h w : G → ℂ}

theorem unique_bit (e : EmptyRows R) (k : K11) :
    (k ∈ layer R false ∧ k ∉ layer R true) ∨
    (k ∉ layer R false ∧ k ∈ layer R true) := by
  by_cases a : k ∈ layer R false
  · refine Or.inl ⟨a,?_⟩
    intro b
    have bad : k ∈ Split.paired R := Finset.mem_inter.mpr ⟨a,b⟩
    rw [e.1] at bad
    exact Finset.notMem_empty _ bad
  · refine Or.inr ⟨a,?_⟩
    by_contra b
    have bad : k ∈ Split.paired Rᶜ := by
      change (show Split.Key from k) ∈ layer Rᶜ false ∩ layer Rᶜ true
      erw [Finset.mem_inter, in_layer, in_layer, Finset.mem_compl, Finset.mem_compl]
      exact ⟨fun z => a ((in_layer _ _ _).mpr z),fun z => b ((in_layer _ _ _).mpr z)⟩
    rw [e.2] at bad
    exact Finset.notMem_empty _ bad

theorem shadow (e : EmptyRows R) : layer Rᶜ false = layer R true := by
  ext k
  rw [in_layer, Finset.mem_compl, ← in_layer]
  rcases unique_bit e k with ⟨on,off⟩ | ⟨off,on⟩
  · exact iff_of_false (not_not.mpr on) off
  · exact iff_of_true off on

theorem short (hq : IsPrimitiveRoot q 22) (c : Columns C) (line : Lines q R C h w) (k : K11) :
    shortWave q (component w true) k =
      component w true 0 + chi q k * component w true 1 := by
  have mem := Split.present (A := R) line.2.1 line.2.2.2
  have off : ∀ i : K11, i ≠ 0 → i ≠ 1 → component w true i = 0 := by
    intro i a b
    apply Split.on_bit mem true i
    erw [c.1, Finset.mem_insert, Finset.mem_singleton]
    exact fun hit => hit.elim a b
  let p : Split.Trace.Probe q R C true 0 1 :=
    ⟨w,mem,by decide,off,Or.inl (entry_ne c line)⟩
  have eqn : shortWave q (component w true) k =
      chi q (k*0) * component w true 0 + chi q (k*1) * component w true 1 := p.row hq k
  rw [eqn, mul_zero, chi_zero, one_mul, mul_one]

theorem right_centre (hq : IsPrimitiveRoot q 22) (e : EmptyRows R) (c : Columns C)
    (line : Lines q R C h w) : component w true 0 + component w true 1 ≠ 0 := by
  intro killed
  have zero : shortWave q (component w true) 0 = 0 := by
    erw [short hq c line, chi_zero, one_mul, killed]
  have a := Split.physical_split hq w false 0
  have b := Split.physical_split hq w true 0
  rw [real_wave, zero, mul_zero, add_zero] at a b
  have sync : tag false 0 ∈ Rᶜ ↔ tag true 0 ∈ Rᶜ := by
    rw [← line.2.2.2 (tag false 0), ← line.2.2.2 (tag true 0), a, b]
  rw [Finset.mem_compl, Finset.mem_compl, ← in_layer, ← in_layer] at sync
  rcases unique_bit e 0 with ⟨on,off⟩ | ⟨off,on⟩
  · exact (sync.mpr off) on
  · exact (sync.mp off) on

/-- Character sum over the selected keys at the given frequency. -/
@[expose] def freq (q : ℂ) (M : Finset K11) (d : K11) := ∑ x ∈ M, chi q (d*x)

theorem right_line (hq : IsPrimitiveRoot q 22) (e : EmptyRows R) (c : Columns C)
    (line : Lines q R C h w) {y : K11} (gap : y ∈ holes C) :
    component w true 0 * freq q (layer R true) (-y) +
    component w true 1 * freq q (layer R true) (1-y) = 0 := by
  have mem := Split.present (A := R) line.2.1 line.2.2.2
  have z := Split.on_bit mem true y (hole_misses c gap)
  have eqn := Split.Trace.stripe_sum hq mem true false y (Finset.mem_compl.mp gap)
  rw [z, mul_zero, shadow e] at eqn
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  unfold freq
  erw [mul_zero, ← eqn, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have present : tag true x ∈ R := (in_layer R true x).mp hx
  erw [Split.Trace.stripe_pair hq mem true false x present,short hq c line,
    show (1-y)*x = -(y*x) + x by ring, neg_mul, chi_add hq]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo.Flat
end
