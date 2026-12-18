module

public import ConductorDescent.Applications.ScalarWindow

/-!
# Tests on the retained pairs

A later test may be made within each window. This
avoids comparing the reports of two different windows.
Their scores lie in disjoint intervals.
-/

public section

namespace ConductorDescent.Pentagon.Scalar

/-- A given condition holds for every opposite pair in the window. -/
@[expose]
def Cover (p : ℕ) (f : ℕ → ℕ) (C : ℕ → ℕ → Prop) (lo hi n : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card = n ∧
    (∀ r ∈ S, (test p f).admits r ∧ lo ≤ f r ∧ f r < hi) ∧
    ∀ r ∈ S, ∀ s ∈ S, r < p → p ≤ s → f r = f s → C r s

variable {p lo mid hi n m : ℕ} {f : ℕ → ℕ} {C : ℕ → ℕ → Prop}

theorem covered {xs : List ℕ} (h : Scan.Window (test p f) lo hi n xs)
    (g : ∀ r ∈ xs, ∀ s ∈ xs, r < p → p ≤ s → f r = f s → C r s) :
    Cover p f C lo hi n := by
  obtain ⟨S,hs,hv,hk⟩ := h
  refine ⟨S,hs,hv,?_⟩
  intro r hr s ht ha hb he
  have hm := opposite ha hb he
  have hn : Scan.Match (test p f) s r := ⟨hm.right.symm,hm.left.symm,hm.zone.symm,Or.inl trivial⟩
  exact g _ (hk r hr s ht hm) _ (hk s ht r hr hn) ha hb he

theorem Cover.join (h : Cover p f C lo mid n) (g : Cover p f C mid hi m)
    (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) : Cover p f C lo hi (n+m) := by
  obtain ⟨A,ha,hA,hX⟩ := h
  obtain ⟨B,hb,hB,hY⟩ := g
  have hn (r s) (hr : r ∈ A) (hs : s ∈ B) : f r ≠ f s :=
    (Nat.lt_of_lt_of_le (hA r hr).2.2 (hB s hs).2.1).ne
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun _ hr hs => hn _ _ hr hs rfl
  refine ⟨A ∪ B,by rw [Finset.card_union_of_disjoint hd, ha, hb],?_,?_⟩
  · intro r hr
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨hu,hl,ht⟩ := hA r hr
      exact ⟨hu,hl,ht.trans_le h₂⟩
    obtain ⟨hu,hl,ht⟩ := hB r hr
    exact ⟨hu,h₁.trans hl,ht⟩
  intro r hr s hs hu hv he
  rcases Finset.mem_union.mp hr with hr | hr <;> rcases Finset.mem_union.mp hs with hs | hs
  · exact hX r hr s hs hu hv he
  · exact (hn _ _ hr hs he).elim
  · exact (hn _ _ hs hr he.symm).elim
  exact hY r hr s hs hu hv he

theorem Cover.complete (h : Cover p f C lo hi n)
    (hcard : ∃ S : Finset ℕ, S.card ≤ n ∧ ∀ r, (test p f).admits r → r ∈ S)
    {r s : ℕ} (hr : (test p f).admits r) (hs : (test p f).admits s)
    (hu : r < p) (hv : p ≤ s) (he : f r = f s) : C r s := by
  obtain ⟨A,ha,hA,hX⟩ := h
  obtain ⟨B,hb,hB⟩ := hcard
  have hl : A ⊆ B := fun t ht => hB t (hA t ht).1
  have hh := Finset.eq_of_subset_of_card_le hl (hb.trans ha.symm.le)
  exact hX r (hh.symm ▸ hB r hr) s (hh.symm ▸ hB s hs) hu hv he

end ConductorDescent.Pentagon.Scalar
