module

public import ConductorDescent.Support.Cycles.Lists
public import ConductorDescent.Interval.LagCounts

/-!
# Detecting a cycle through one

A cycle of a different prime length contributes at most one entry
whose qth power is one. A q-cycle that misses one contributes none.
-/

public section

namespace ConductorDescent

open Boundary ConductorDescent.Interval

variable {k q : ℕ} {X : Multiset ℂ} {L : List CycleData}

theorem Boundary.cycle_divides {a : ℂ} (qp : q.Prime) (ha : a ∈ roots k)
    (letters : AllLetters k (cycleBag q a)) : q ∣ k := by
  have mem : a * root q ∈ cycleBag q a := by
    unfold cycleBag rowBag
    exact Multiset.mem_map.mpr ⟨⟨1,qp.one_lt⟩,Finset.mem_univ_val _,by simp⟩
  have hit : (a * root q) ^ k = 1 := letters _ mem
  rw [mul_pow,ha,one_mul] at hit
  exact ((root_primitive q qp.ne_zero).pow_eq_one_iff_dvd _).mp hit

theorem Decomposes.base_budget (h : Decomposes k X L) (hk : k ≠ 0) (qp : q.Prime)
    (miss : ∀ c ∈ L, c.1 = q → 1 ∉ cycleBag c.1 c.2) :
    powerCount q 1 X + (L.map Prod.fst).count q ≤ L.length := by
  induction L generalizing X with
  | nil =>
    rw [h.2]
    simp [powerCount]
  | cons c L ih =>
    obtain ⟨p,_,ha,Y,rfl,tail⟩ := cons_iff.mp h
    have lower := ih tail (fun d hd => miss d (List.mem_cons_of_mem _ hd))
    rw [powerCount_add,List.map_cons,List.count_cons,List.length_cons]
    by_cases e : c.1 = q
    · have avoid := miss c (by simp) e
      rw [e] at avoid ⊢
      have zero : powerCount q 1 (cycleBag q c.2) = 0 := by
        apply Multiset.count_eq_zero_of_notMem
        intro mem
        obtain ⟨z,hz,hit⟩ := Multiset.mem_map.mp mem
        apply avoid
        apply cycle_mem qp (letter_ne_zero hk ha)
        rw [one_pow,← cycle_power qp hz]
        exact hit.symm
      rw [zero]
      simp only [beq_self_eq_true,ite_true]
      omega
    have top := powerCount_other hk qp p e 1 ha
    simp only [beq_iff_eq,e,ite_false]
    omega

theorem Decomposes.hits_one (h : Decomposes k X L) (hk : k ≠ 0) (qp : q.Prime)
    (mem : q ∈ L.map Prod.fst) (enough : L.length ≤ powerCount q 1 X) :
    ∃ c ∈ L, c.1 = q ∧ 1 ∈ cycleBag c.1 c.2 := by
  by_contra! miss
  have := h.base_budget hk qp miss
  have := List.count_pos_iff.mpr mem
  omega

end ConductorDescent
