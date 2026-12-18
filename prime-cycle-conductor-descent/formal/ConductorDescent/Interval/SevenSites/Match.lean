module

public import ConductorDescent.Interval.SevenSites.Labels
import ConductorDescent.Interval.SevenSites.CheckLabels

/-!
# What opposite scores force

The table has no other role. In particular, we never need
to infer equality of two rows from equality of their scores.
-/

public section

namespace ConductorDescent.Interval.SevenSites

private theorem small (u : Word) : mass u ≤ 7 := by
  unfold mass
  rw [seven_eq]
  calc
    _ ≤ ∑ _i : Site, (1:ℕ) := Finset.sum_le_sum fun i _ => by split <;> decide
    _ = 7 := by decide

private theorem packed {m n r s : ℕ} (hm : m ≤ 7) (hn : n ≤ 7)
    (h : n + 8 * s = m + 8 * r) : m = n ∧ r = s := by omega

private theorem sign_choice : ∀ r s : Digit, (r*r).val = (s*s).val → s = r ∨ s = -r := by
  decide +kernel

/-- All nonzero digits of either word are equal up to a common sign for
that word. The two words have the same number of nonzero sites. -/
@[expose] def Match (u v : Word) : Prop :=
  mass u = mass v ∧ ∃ r, Flat u r ∧ (Flat v r ∨ Flat v (-r))

theorem matching {u v : Word} (hu : stock base u = 0) (hv : stock base v = 0)
    (h : score base u + score base v = 0) : Match u v := by
  obtain ⟨a,ha⟩ := valid u hu
  obtain ⟨b,hb⟩ := valid v hv
  have hc : slot (score base u) = slot (score base v) := by
    rw [slot,slot,eq_neg_of_add_eq_zero_left h,Int.natAbs_neg]
  rw [hc,b] at a
  have u7 := small u
  have v7 := small v
  have p : (first u * first u).val < 5 := (first u * first u).isLt
  have q : (first v * first v).val < 5 := (first v * first v).isLt
  have eq : mark v = mark u := a
  simp only [mark] at eq
  clear a b
  by_cases fu : Flat u (first u) <;> by_cases fv : Flat v (first v)
  · simp only [fu,fv,↓reduceIte] at eq
    obtain ⟨mass_eq, digit_eq⟩ := packed u7 v7 eq
    refine ⟨mass_eq, first u, fu, ?_⟩
    rcases sign_choice (first u) (first v) digit_eq with he|he
    · exact .inl (he ▸ fv)
    exact .inr (he ▸ fv)
  all_goals
    have nz : score base u ≠ 0 := by
      intro u0
      have v0 : score base v = 0 := by omega
      first | exact fu (ha u0) | exact fv (hb v0)
    simp only [fu,fv,↓reduceIte] at eq
    split_ifs at eq <;> first | contradiction | omega

end ConductorDescent.Interval.SevenSites
