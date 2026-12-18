module

public import ConductorDescent.Applications.CoverLevels
import ConductorDescent.Applications.RefinementFourier
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Counting contributions to one displacement

For a positive displacement, each contributing pair of levels
is determined by its lower endpoint. At any primitive time
character a single such contribution has nonzero transform.
-/

public section

namespace ConductorDescent.NineMotion

open Motion Crossings HeightFactors Finset

/-- Lower endpoints of the pairs of levels separated by `r`. -/
@[expose]
def starts (S : Finset ℤ) (r : ℤ) : Finset ℤ :=
  S.filter fun d => d + r ∈ S

/-- One directed product. -/
@[expose]
def term (U : Heights) (r d : ℤ) : ResidueWord :=
  cross (level U (d + r)) (level U d)

variable {U V : Heights} {r d : ℤ}

theorem mem_starts {S : Finset ℤ} :
    d ∈ starts S r ↔ d ∈ S ∧ d + r ∈ S := mem_filter

private theorem column (U : Heights) (r : ℤ) (t : CyclicTime 29) :
    ∑ d ∈ starts (levels U) r, term U r d t =
      ∑ i, if difference U t i = r then 1 else 0 := by
  simp only [term, cross]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (U (i * t))]
  · have he : difference U t i = r ↔ U i = U (i * t) + r := by
      rw [difference]
      omega
    simp [level, he]
  · intro d _ hn
    simp only [level, ite_eq_right (Ne.symm hn), mul_zero]
  intro hn
  have he : U i ≠ U (i * t) + r := fun h =>
    hn (mem_starts.mpr ⟨member.mpr ⟨_, rfl⟩, member.mpr ⟨i, h⟩⟩)
  simp only [level, ite_eq_right he, zero_mul]

theorem columns (hc : Counts 0 U V) (hr : 0 < r) (t : CyclicTime 29) :
    (∑ d ∈ starts (levels U) r, term U r d t) +
      (∑ d ∈ starts (levels V) r, term V r d t) = 0 := by
  rw [column, column]
  exact lag_sum hc t (fun x => if x = r then 1 else 0) (ite_eq_right hr.ne)

private theorem one_product (hc : RowCounts U) (hr : 0 < r)
    (hd : d ∈ starts (levels U) r) : term U r d ≠ 0 := by
  have : NeZero (↑(29 : ℕ) : ZMod 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot
    (AlgebraicClosure (ZMod 5)) 29
  have hl := member.mp (mem_starts.mp hd).1
  have hh := member.mp (mem_starts.mp hd).2
  have hx := spectrum hω (j := -1) (by decide) hc hh hl (by omega)
  have hy := spectrum hω (j := 1) (by decide) hc hl hh (by omega)
  intro hz
  apply mul_ne_zero hx hy
  rw [← Refinement.hat_cross hω, ← term, hz]
  simp [hat]

/-- No occupied displacement can have just one contributing pair. -/
theorem not_one (hc : Counts 0 U V) (hr : 0 < r) :
    (starts (levels U) r).card + (starts (levels V) r).card ≠ 1 := by
  intro ht
  have h := columns hc hr
  rcases (show ((starts (levels U) r).card = 1 ∧ (starts (levels V) r).card = 0) ∨
      ((starts (levels U) r).card = 0 ∧ (starts (levels V) r).card = 1) by omega)
      with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · obtain ⟨a, ha⟩ := card_eq_one.mp hu
    apply one_product hc.first hr (d := a) (by rw [ha]; exact mem_singleton_self a)
    funext t
    simpa only [ha, card_eq_zero.mp hv, sum_singleton, sum_empty, add_zero,
      Pi.zero_apply] using h t
  obtain ⟨a, ha⟩ := card_eq_one.mp hv
  apply one_product hc.second hr (d := a) (by rw [ha]; exact mem_singleton_self a)
  funext t
  simpa only [ha, card_eq_zero.mp hu, sum_singleton, sum_empty, zero_add,
    Pi.zero_apply] using h t

end ConductorDescent.NineMotion
