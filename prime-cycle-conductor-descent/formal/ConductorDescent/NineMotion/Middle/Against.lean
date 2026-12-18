module

public import ConductorDescent.NineMotion.Middle.BothRings
public import ConductorDescent.NineMotion.Middle.Pool
public import ConductorDescent.NineMotion.Middle.Offer

/-!
# Joining groups of residual profiles

Each interval supplies all possible remaining rows for its
first masks. A failed square test for each autocorrelation
therefore excludes the whole interval.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

/-- All candidate codes for the stated range of seed indices. -/
def Covers (a b : ℕ) (xs : List ℕ) : Prop :=
  ∀ {i r : ℕ} {d : Site} {T U V : Mask}, a ≤ i → i < b →
    Pairs.Match i r d T U V → Rows.code U V ∈ xs

/-- No pair uses a seed in the indicated range. -/
def Absent (a b : ℕ) : Prop :=
  ∀ {i r : ℕ} {d : Site} {T U V : Mask}, a ≤ i → i < b →
    Pairs.Match i r d T U V → False

variable {a b c : ℕ} {xs ys : List ℕ}

theorem single_row (h : checked a xs) : Covers a (a+1) xs := by
  intro i r d T U V hl hu hm
  obtain rfl : i = a := by omega
  exact h.member hm

theorem Covers.join (h : Covers a b xs) (g : Covers b c ys) :
    Covers a c (xs ++ ys) := by
  intro i r d T U V hl hu hm
  rw [List.mem_append]
  rcases lt_or_ge i b with ht|ht
  · exact Or.inl (h hl ht hm)
  exact Or.inr (g ht hu hm)

theorem Covers.none (h : Covers a b xs)
    (hh : xs.length ≤ 1024 ∧ bank.all (miss xs) = true) : Absent a b := by
  intro i r d T U V hl hu hm
  obtain ⟨u,hg,hr⟩ := represented hm.other.1
  rw [complete] at hg
  exact excluded hh.1 (List.all_eq_true.mp hh.2 u hg) (h hl hu hm) (hr.pass hm.other)

theorem Absent.join (h : Absent a b) (g : Absent b c) : Absent a c := by
  intro i r d T U V hl hu hm
  rcases lt_or_ge i b with ht|ht
  · exact h hl ht hm
  exact g ht hu hm

theorem Absent.reject (h : Absent 0 b) {i r : ℕ} {d : Site} {T U V : Mask}
    (hu : i < b) (hm : Pairs.Match i r d T U V) : False :=
  h (Nat.zero_le _) hu hm

end ConductorDescent.NineMotion.Middle.Square
