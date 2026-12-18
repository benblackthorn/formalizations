module

public import ConductorDescent.Applications.RefinementConclusion
import ConductorDescent.Applications.MotionReadCounts

/-!
# The signed-mask conclusion on arbitrary time coordinates

Controlling the missing residue under negation and permutation
transports the sparse case to all opposite pairs.
-/

public section

namespace ConductorDescent.Refinement

open Motion

open DigitCheck OddCatalog

variable {U V : Heights}

private theorem reflect_full (h : Full (recode id (reverse V))) : Full V := by
  intro k
  obtain ⟨i, hi⟩ := h ⟨(4 - k.val) % 4, Nat.mod_lt _ (by decide)⟩
  exact ⟨i⁻¹, by simp only [recode, id_eq, reverse] at hi; omega⟩

private theorem read_full {e : Equiv.Perm (CyclicTime 29)} (h : Full (U ∘ e)) :
    Full U := by
  intro k
  obtain ⟨i, hi⟩ := h k
  exact ⟨e i, hi⟩

private theorem related {n : ℕ} (hn : n < 327)
    (hr : Relates (oddSites U) (oddSites V) (leftMask n) (rightMask n))
    (hu : FourCodes U) (hv : FourCodes V) (hc : Counts 4 U V) (hs : ¬Full U) (ht : ¬Full V) :
    Unsplit 4 U ∧ Unsplit 4 V := by
  obtain ⟨a, b, c, e, ha, he, hx, hy⟩ := hr
  have read (W : Heights) (hw : FourCodes W) (hm : oddSites W = pull a e (rightMask n))
      (hh : Counts 4 U W) (hk : ¬Full W) : Unsplit 4 U ∧ Unsplit 4 W := by
    have hp := full_refinement all_settled hn (fun _ => hu _) (fun _ => hw _)
      (axis_mask ha hx) (axis_mask ha hm) (hh.read ha b e)
      (not_or.mpr ⟨fun h => hs (read_full h), fun h => hk (read_full h)⟩)
    exact ⟨hp.1.read, hp.2.read⟩
  rcases he with rfl | rfl
  · exact read V hv hy hc ht
  have hp := read _ (recode_bits _ _) (reverse_mask hy) hc.reflected
    (fun h => ht (reflect_full h))
  exact ⟨hp.1, hp.2.reflected⟩

theorem sparse (ho : OddPair (oddSites U) (oddSites V))
    (hu : FourCodes U) (hv : FourCodes V) (hc : Counts 4 U V) (hs : ¬Full U) (ht : ¬Full V) :
    Unsplit 4 U ∧ Unsplit 4 V := by
  obtain ⟨r, hr, he⟩ := covers ho
  obtain ⟨n, hn, rfl⟩ := reaches hr
  rw [← (physical hn).1, ← (physical hn).2] at he
  rcases he with he | he
  · exact related hn he hu hv hc hs ht
  exact (related hn he hv hu hc.swap ht hs).symm

theorem sparse_codes (ho : OddPair (oddSites U) (oddSites V)) (hc : Counts 0 U V)
    (hs : ¬Full U) (ht : ¬Full V) : Unsplit 4 U ∧ Unsplit 4 V := by
  have keep (X : Heights) : Compatible id X := fun _ _ => rfl
  have bits (X : Heights) : oddSites (recode id X) = oddSites X :=
    recode_odd (g := id) (fun _ => rfl) X
  have same (X : Heights) : Full (recode id X) ↔ Full X := by simp [Full, recode]
  have he := sparse (by rwa [bits U, bits V]) (recode_bits id U) (recode_bits id V)
    (hc.carry rfl (keep U) (keep V)) (mt (same U).mp hs) (mt (same V).mp ht)
  have lift (X : Heights) (hx : Unsplit 4 (recode id X)) : Unsplit 4 X := by
    intro i j hij
    have hl := hx i j
    simp only [recode, id_eq] at hl
    omega
  exact ⟨lift U he.1, lift V he.2⟩

end ConductorDescent.Refinement
