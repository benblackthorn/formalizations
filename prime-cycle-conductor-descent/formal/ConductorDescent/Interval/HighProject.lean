module

public import ConductorDescent.Interval.HighRead

/-!
# Divisibility by five at each nonzero difference

The identity shift has no nonzero difference, so all lifts
can be counted together.
-/

public section

namespace ConductorDescent.Interval.High

open ConductorDescent.Interval.Dyadic

open Finset Digits
open scoped Classical

universe u v

variable {p : ℕ} [NeZero p] {G : Type u} [Fintype G] [Group G] {A : G → Fin p}
  {Q : Type v} [CommGroup Q] [Fintype Q] {a b : Q} {c : Bool} {π : G →* Q}

theorem Inventory.chart {i j k : Fin p} (h : Inventory A i j k) (allowed : p = 5 ∨ p = 7)
    (P : Points a b c) (onto : Function.Surjective π) (size : population π univ 1 = 4) :
    Chart (pack (table π A) a b) (i.val,j.val,k.val) := by
  have four (q : Q) : (∑ s, (wide (table π A q)).get s) = 4 := by
    rw [get_sum allowed,table_size,population_equal onto,size]
  refine ⟨four 1,four a,four b,four _,Row.get_injective ?_⟩
  funext s
  simp only [pack,coarse,Row.get_plus,get_wide,inventory_read allowed i j k]
  split
  · rename_i hs
    have eq := table_total π A ⟨s.val,hs⟩
    rw [P.sum,h] at eq
    exact eq
  simp

/-- The entire high row carries multiples of five at nonzero differences. -/
@[expose]
def Rule (A : G → Fin p) : Prop :=
  ∀ t : G, t ≠ 1 → ∀ d, d ≠ 0 → 5 ∣ column A t d

omit [CommGroup Q] [Fintype Q] in
theorem Rule.all (h : Rule A) (t : G) (d : Fin p) (hd : d ≠ 0) : 5 ∣ column A t d := by
  by_cases e : t = 1
  · simp [column,e,Ne.symm hd]
  exact h t e d hd

theorem Rule.mass (h : Rule A) (π : G →* Q) (q : Q) (d : Fin p) (hd : d ≠ 0) :
    5 ∣ Digits.mass (table π A) q d := by
  rw [← fibre_mass]
  exact dvd_sum fun t _ => h.all t d hd

theorem Rule.limit (h : Rule A) (π : G →* Q) (d : Fin p) (hd : d ≠ 0) :
    Digits.mass (table π A) 1 d = 0 ∨ 5 ≤ Even.cap (table π A) 1 d := by
  by_cases e : 5 ≤ Even.cap (table π A) 1 d
  · exact .inr e
  left
  rw [← fibre_mass]
  refine sum_eq_zero fun t ht => ?_
  have bound := Even.column_le π A t d
  rw [(mem_filter.mp ht).2] at bound
  have := h.all t d hd
  omega

private theorem valid (allowed : p = 5 ∨ p = 7) {d : ℕ} (h : d ∈ columns) :
    ∃ i : Fin p, i.val = d ∧ i ≠ 0 := by
  simp only [columns,List.mem_cons,List.not_mem_nil,or_false] at h
  exact ⟨⟨d,by omega⟩,rfl,by intro eq; have := congrArg Fin.val eq; simp at this; omega⟩

theorem Rule.half (h : Rule A) (allowed : p = 5 ∨ p = 7) (π : G →* Q) (P : Points a b c) :
    halfTest p (coarse (pack (table π A) a b)) = true := by
  refine List.all_eq_true.mpr fun d hd => ?_
  obtain ⟨i,rfl,ne⟩ := valid allowed hd
  rw [read_two allowed P _ i hd,beq_iff_eq]
  exact Nat.mod_eq_zero_of_dvd (dvd_add (h.mass π _ _ ne) (h.mass π _ _ ne))

theorem Rule.fibres (h : Rule A) (allowed : p = 5 ∨ p = 7) (π : G →* Q) (P : Points a b c) :
    fibreTest p (pack (table π A) a b) = true := by
  refine List.all_eq_true.mpr fun d hd => ?_
  obtain ⟨i,rfl,ne⟩ := valid allowed hd
  simp only [read_four allowed P _ i hd,read_cap allowed P _ i hd,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨Nat.mod_eq_zero_of_dvd (h.mass π _ _ ne),h.limit π _ ne⟩

end ConductorDescent.Interval.High
