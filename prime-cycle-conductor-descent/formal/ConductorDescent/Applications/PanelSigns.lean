module

public import ConductorDescent.Applications.PanelStock

/-!
# The inventory tests on two reports

Each centred sign map has three unordered obstructions among
the four nonzero classes. For either map at least one of the
reports has to contain such an obstruction.
-/

public section

namespace ConductorDescent.Pentagon.Panels

/-- Pairs obstructing the first map. -/
@[expose]
def first : List (ℕ × ℕ) := [(1,3),(2,3),(2,4)]

/-- Pairs obstructing the second map. -/
@[expose]
def second : List (ℕ × ℕ) := [(3,4),(1,4),(1,2)]

/-- Some two specified classes are present. -/
@[expose]
def clash (xs : List (ℕ × ℕ)) (x : ℕ) :=
  xs.any fun p => decide (0 < supply x p.1) && decide (0 < supply x p.2)

/-- The two thickness tests and the two pairwise obstructions. -/
@[expose]
def passes (x y : ℕ) :=
  (both x 1 + both y 1 != 1) && (both x 2 + both y 2 != 1) &&
  (clash first x || clash first y) && (clash second x || clash second y)

private abbrev Detect (xs : List (ℕ × ℕ)) (k : Digit 5) :=
  ∀ d e : Digit 5, signMap k (d-e) ≠ signMap k d - signMap k e →
    (d.val%5,e.val%5) ∈ xs ∨ (e.val%5,d.val%5) ∈ xs

private theorem first_detect : Detect first 1 := by decide +kernel

private theorem second_detect : Detect second 2 := by decide +kernel

variable {x y : ℕ} {xs : List (ℕ × ℕ)} {k : Digit 5}

private theorem carries (h : Parity.Good (Parity.read x)) (hd : Detect xs k)
    (hn : clash xs x ≠ true) : Carries k (stock (Parity.read x)) := by
  intro d e h₁ h₂
  by_contra hh
  have p : 0 < supply x (d.val%5) := by rw [first_digit h]; omega
  have q : 0 < supply x (e.val%5) := by rw [first_digit h]; omega
  apply hn
  rw [clash, List.any_eq_true]
  rcases hd d e hh with hv | hv
  · exact ⟨_,hv,by simp [p,q]⟩
  exact ⟨_,hv,by simp [q,p]⟩

private theorem detected (h : Parity.Eligible x y) (hk : k = 1 ∨ k = 2)
    (hd : Detect xs k) : (clash xs x || clash xs y) = true := by
  rw [Bool.or_eq_true]
  by_contra! hh
  exact h.extra.2 k hk ⟨carries h.left hd hh.1,carries h.right hd hh.2⟩

theorem passed (h : Parity.Eligible x y) : passes x y = true := by
  simp only [passes, Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨⟨full_pair h 1 (Or.inl rfl),full_pair h 2 (Or.inr rfl)⟩,
    detected h (Or.inl rfl) first_detect⟩, detected h (Or.inr rfl) second_detect⟩

end ConductorDescent.Pentagon.Panels
