module

public import ConductorDescent.NineMotion.Middle.Survivors

/-!
# Two forms of the covering check

Use whole blocks of consecutive keys for nonzero skew. The
single zero key requires more intervals, so there we join
consecutive ranges of the step index itself.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Panel

open Lanes Search Finset

/-- A key that survives the initial tests, with every step covered. -/
@[expose] def covered (P : ℤ → Weights → Prop) (t : ℕ) : Prop :=
  initial t ∧ live t ∧ ∀ u < limit, resolves P t u

/-- A linked packet with k final flags and all keys in the half-open interval [l,u). -/
@[expose] def whole (z : Packet) (l u k : ℕ) : Prop :=
  0 < rows z ∧ rows z < 2^width-1 ∧ linked z 0 ∧
  Scan.starter (rows z) width (keys z) = stripe (rows z) width ∧
  Scan.sweep (rows z) width (keys z) = stripe (rows z) width ∧
  l ≤ keyAt z 0 ∧ keyAt z (rows z-1) < u ∧
  Lanes.count (rows z) width (lastBits z) = k

instance (z : Packet) (l u k : ℕ) : Decidable (whole z l u k) := by
  unfold whole
  infer_instance

/-- Every index from l up to but excluding u resolves the blank key. -/
@[expose] def interval (P : ℤ → Weights → Prop) (l u : ℕ) : Prop :=
  ∀ i, l ≤ i → i < u → resolves P blank i

/-- A linked part of the blank-key search starting at l and reaching at least u. -/
@[expose] def segment (z : Packet) (l u : ℕ) : Prop :=
  0 < rows z ∧ l < limit ∧ linked z l ∧ keyAt z (rows z-1) = blank ∧
    u ≤ right z (rows z-1)+1

instance (z : Packet) (l u : ℕ) : Decidable (segment z l u) := by
  unfold segment
  infer_instance

variable {z : Packet} {l u k v : ℕ} {P : ℤ → Weights → Prop}

theorem whole_tally (h : whole z l u k) (ok : answers P z) :
    Tally (covered P) l u k := by
  obtain ⟨hn,hw,chain,valid,live',first,last,c⟩ := h
  rw [count_keys hw] at c
  refine Tally.list (keyAt z) c ?_ ?_
  · intro i hi
    obtain ⟨mem,he⟩ := mem_filter.mp hi
    have hr := mem_range.mp mem
    have h1 := monotone chain.1 (Nat.zero_le i) hr
    have h2 := monotone chain.1 (show i ≤ rows z-1 by omega) (by omega)
    refine ⟨first.trans h1,h2.trans_lt last,?_,?_,fun s hs => ?_⟩
    · exact (Scan.starter_bit (by decide : 32 ≤ width) (keys z) hr).mp (by
        rw [valid,one (by decide) hr])
    · exact (Scan.sweep_bit (by decide : 32 ≤ width) (keys z) hr).mp (by
        rw [live',one (by decide) hr])
    exact resolves_in chain (by decide) ok hr (Nat.zero_le _) (by omega)
  intro i hi j hj hij
  exact earlier chain.1 (mem_filter.mp hi).2 hij (mem_range.mp (mem_filter.mp hj).1)

theorem segment_interval (h : segment z l u) (ok : answers P z) : interval P l u := by
  obtain ⟨hn,ha,chain,last,endAt⟩ := h
  intro i hi hj
  rw [← last]
  exact resolves_in chain ha ok (by omega) hi (by omega)

theorem interval.join (h : interval P l u) (g : interval P u v) : interval P l v := by
  intro i hi hj
  rcases lt_or_ge i u with hl|hl
  · exact h i hi hl
  exact g i hl hj

end ConductorDescent.NineMotion.Middle.Panel
