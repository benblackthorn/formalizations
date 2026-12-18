module

public import ConductorDescent.Applications.LowSeats
import ConductorDescent.Applications.LowCentre

/-!
# The coordinate choices distinguish all placed rows

Recover the two multipliers from the moment-free tests on the
histograms, then the shift from the zero class and the last
reflection from its binary orientation.
-/

public section

namespace ConductorDescent.Nineteen.Low

variable {u v : Word} {w z : Coordinates}

private theorem clock_choice (h : Candidate u) {a : ZMod 19} (ha : a ∈ clocks u) :
    Free u ∨ (Repeated u ∧ a = 1) := by
  by_cases hf : Free u
  · exact Or.inl hf
  rw [clocks, ite_eq_right hf, Finset.mem_singleton] at ha
  exact Or.inr ⟨h.clock.resolve_left hf, ha⟩

private theorem digit_choice (h : Candidate u) {b : ZMod 5} (hb : b ∈ letters u) :
    Prompt u ∨ (Silent u ∧ b = 1) := by
  by_cases hf : Prompt u
  · exact Or.inl hf
  rw [letters, ite_eq_right hf, Finset.mem_singleton] at hb
  exact Or.inr ⟨h.digits.resolve_left hf, hb⟩

theorem common (hu : Candidate u) (hv : Candidate v) (hw : w ∈ seats u) (hz : z ∈ seats v)
    (he : Agree (seated u w) (seated v z)) : w.1 = z.1 := by
  obtain ⟨ha, hb, _⟩ := pieces hw
  obtain ⟨ha', hb', _⟩ := pieces hz
  obtain ⟨hw₁, hw₂⟩ := seat_nonzero hw
  obtain ⟨hz₁, hz₂⟩ := seat_nonzero hz
  unfold seated at he
  have hh (t : ZMod 19) (ht : t ∈ times) := he.1 _ ht
  simp only [score_placed u _ hw₁ hw₂, score_placed v _ hz₁ hz₂] at hh
  have hm := time_unique (clock_mem ha) (clock_mem ha') hh
    (clock_choice hu ha) (clock_choice hv ha')
  rw [← hm] at he
  exact Prod.ext hm (letter_unique hw₂ hz₂ (he.letters hw₁ hw₂ hz₂)
    (digit_choice hu hb) (digit_choice hv hb'))

private theorem same_words (hu : Candidate u) (hv : Candidate v) {s r : Bool}
    (hs : s ∈ directions u) (hr : r ∈ directions v) (he : reflect u s = reflect v r) :
    u = v ∧ s = r := by
  cases s <;> cases r
  · exact ⟨he, rfl⟩
  · change u = reverse v at he
    have h := hu.oriented
    rw [he, reverse_reverse] at h
    exact (Nat.not_lt_of_ge h (dir_lt hr)).elim
  · change reverse u = v at he
    have h := hv.oriented
    rw [← he, reverse_reverse] at h
    exact (Nat.not_lt_of_ge h (dir_lt hs)).elim
  refine ⟨?_, rfl⟩
  change reverse u = reverse v at he
  rw [← reverse_reverse u, he, reverse_reverse]

theorem distinguish (hu : Candidate u) (hv : Candidate v)
    (hw : w ∈ seats u) (hz : z ∈ seats v) (he : seated u w = seated v z) :
    u = v ∧ w = z := by
  have hm := common hu hv hw hz (agree_of_eq he)
  obtain ⟨ha, hb⟩ := seat_nonzero hw
  unfold seated at he
  rw [← hm] at he
  obtain ⟨hc, hr⟩ := placement_eq hu.good hu.wide hu.centred hv.centred ha hb he
  obtain ⟨he', hs⟩ := same_words hu hv (pieces hw).2.2 (pieces hz).2.2 hr
  exact ⟨he', Prod.ext hm (Prod.ext hc hs)⟩

theorem placed_domain (hu : Candidate u) (hw : w ∈ seats u) :
    Good (seated u w) ∧ Wide (seated u w) := by
  obtain ⟨ha, hb⟩ := seat_nonzero hw
  exact ⟨placed_good hu.good ha hb _ _, placed_wide hu.wide ha hb _ _⟩

theorem Coupled.original (h : Coupled (seated u w) (seated v z))
    (hu : Candidate u) (hv : Candidate v) (hw : w ∈ seats u) (hz : z ∈ seats v) :
    Coupled u v := by
  have hm := common hu hv hw hz h.agree
  obtain ⟨ha, hb⟩ := seat_nonzero hw
  unfold seated at h
  rw [← hm] at h
  exact h.restore ha hb

end ConductorDescent.Nineteen.Low
