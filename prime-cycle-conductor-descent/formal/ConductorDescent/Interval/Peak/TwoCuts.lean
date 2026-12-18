module

public import ConductorDescent.Interval.Peak.Blocks
import ConductorDescent.Interval.Peak.Freeze

/-!
# In a two-level row a nonzero height difference signals an exit or an entrance
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

open Boundary

namespace Balanced

variable {I J : G → Idx} {a b : Fin 3 → ℤ} {x y d : ℤ}

/-- Sites assigned an odd height by the slot map I and the height triple a. -/
@[expose] noncomputable def moving (I : G → Idx) (a : Fin 3 → ℤ) :=
  oddSites (fun z => (I z).elim 0 a)

omit [Group G] in
theorem card_moving (pos : 0 < p) (h : Blocks p I) (ha : Two a) :
    (moving I a).card = 2*p := by
  obtain ⟨R,rfl⟩ := h.assign pos
  exact (odd_card pos (R.lifting a)).trans (by rw [show (oddSites a).card = 2 from ha])

private theorem cuts_by_parity (I : G → Idx) (k : ℤ) (odd : Odd k)
    (levels : ∀ i : Idx, i.elim 0 a = k ∨ i.elim 0 a = 0) (t : G) (nz : d ≠ 0) :
    transitions I a d t = if |d| = |k| then cross (moving I a) t else 0 := by
  have nz' : k ≠ 0 := by rw [Int.odd_iff] at odd; omega
  have lifted (z : G) : (I z).elim 0 a = if z ∈ moving I a then k else 0 := by
    have mem : z ∈ moving I a ↔ Odd ((I z).elim 0 a) := by simp [moving,oddSites]
    rcases levels (I z) with h|h <;> simp [mem,h,odd]
  split
  next h =>
    rw [abs_eq_max_neg,abs_eq_max_neg] at h
    rcases show d = k ∨ d = -k by omega with hd|hd
    · unfold transitions cross cuts
      apply congrArg Finset.card
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_compl,lifted]
      by_cases m : z ∈ moving I a <;> by_cases u : z*t ∈ moving I a <;> simp [m,u] <;> omega
    rw [← cross_compl]
    unfold transitions cross cuts
    apply congrArg Finset.card
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_compl,lifted]
    by_cases m : z ∈ moving I a <;> by_cases u : z*t ∈ moving I a <;> simp [m,u] <;> omega
  next h =>
    unfold transitions
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro z hz
    have e := (mem_filter.mp hz).2
    rw [lifted,lifted] at e
    rw [abs_eq_max_neg,abs_eq_max_neg] at h
    split_ifs at e <;> omega

theorem count_cuts (I : G → Idx) (h : MatchesTriple a ![x,x,0]) (odd : Odd x)
    (t : G) (nz : d ≠ 0) :
    transitions I a d t = if |d| = |x| then cross (moving I a) t else 0 := by
  obtain ⟨k,e,l⟩ := triple_values h
  rcases e with rfl|rfl
  · exact cuts_by_parity I _ odd l t nz
  simpa only [abs_neg] using cuts_by_parity I _ (odd_neg.mpr odd) l t nz

theorem regular_dvd {S : Finset G} (a : S.card = 2*p)
    (h : ∀ t : G, t ≠ 1 → cuts S S t = p) (t : G) : p ∣ cross S t := by
  by_cases e : t = 1
  · rw [e,cross_one]
    exact dvd_zero _
  have eq := cross_add_overlap S t
  rw [h _ e] at eq
  exact dvd_of_eq (by omega)

end Balanced

end ConductorDescent.Interval.Peak
