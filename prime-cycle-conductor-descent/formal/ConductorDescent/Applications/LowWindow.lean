module

public import ConductorDescent.Applications.LowRoster

/-!
# Partitioning by the zero-bin signature

The shared zero-bin signature is an integer between zero and
262143. Consecutive intervals contribute disjoint families with
no possible cross matches.
-/

public section

namespace ConductorDescent.Nineteen.Low

/-- A separated collection with bounded signature and prescribed total weight. -/
@[expose]
def Window (start len n : ℕ) : Prop :=
  ∃ S : Finset Word, (∀ u ∈ S, Candidate u ∧ start ≤ score u 1 ∧ score u 1 < start+len) ∧
    Separated S ∧ ∑ u ∈ S, mass u = n

theorem Window.join {start a b n m : ℕ} (ha : Window start a n) (hb : Window (start+a) b m) :
    Window start (a+b) (n+m) := by
  classical
  obtain ⟨S, hS, hp, hn⟩ := ha
  obtain ⟨T, hT, hq, hm⟩ := hb
  have hd (u v) (hu : u ∈ S) (hv : v ∈ T) : score u 1 ≠ score v 1 :=
    (Nat.lt_of_lt_of_le (hS u hu).2.2 (hT v hv).2.1).ne
  refine ⟨S ∪ T, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨h, h₁, h₂⟩ := hS u hu
      exact ⟨h, h₁, by omega⟩
    obtain ⟨h, h₁, h₂⟩ := hT u hu
    exact ⟨h, by omega, by omega⟩
  · intro u hu v hv h
    have he := h.score_eq (a := 1) (by decide : (1 : ZMod 19) ≠ 0)
    rcases Finset.mem_union.mp hu with hu | hu <;>
      rcases Finset.mem_union.mp hv with hv | hv
    · exact hp _ hu _ hv h
    · exact hd _ _ hu hv he
    · exact hd _ _ hv hu he.symm
    exact hq _ hu _ hv h
  have he : Disjoint S T := Finset.disjoint_left.mpr fun _ hu hv => hd _ _ hu hv rfl
  rw [Finset.sum_union he, hn, hm]

theorem Window.binary {len : ℕ} (h : Window 0 len 632215584) :
    BinarySupport (CyclicTime 19) := by
  obtain ⟨S, hs, hp, ht⟩ := h
  exact binary_of_roster ⟨S, fun u hu => (hs u hu).1, hp, ht⟩

end ConductorDescent.Nineteen.Low
