module

public import ConductorDescent.Applications.NativeAddress
public import ConductorDescent.Applications.NativeUnion

/-!
# Checking consecutive addresses in one comparison

A window fixes the first two linear moments and an interval of
quadratic addresses. Comparisons from consecutive intervals can be
joined since the quadratic address must agree across any pair.
-/

public section

namespace ConductorDescent.Nineteen

/-- All restrictions for a window apart from its address bounds. -/
@[expose]
def Eligible (x y : ℕ) (u : Word) : Prop :=
  Flat u ∧ centre u 0 = 0 ∧ zeroCode u ≤ zeroCode (reverse u) ∧
    moment u 1 1 = ↑x ∧ moment u 1 2 = ↑y

/-- A separated collection in a window with its weight sum. -/
@[expose]
def Window (x y start len total : ℕ) : Prop :=
  Catalog (fun u => Eligible x y u ∧ start ≤ zone u ∧ zone u < start+len) weight total

theorem Window.join {x y start a b n m : ℕ}
    (hw : Window x y start a n) (hv : Window x y (start+a) b m) :
    Window x y start (a+b) (n+m) := by
  refine Catalog.join hw hv zone (fun h => h.zone_eq) ?_ ?_ ?_
  · intro u v hu hv'
    exact (Nat.lt_of_lt_of_le hu.2.2 hv'.2.1).ne
  · rintro u ⟨h, h₁, h₂⟩
    exact ⟨h, h₁, by omega⟩
  rintro u ⟨h, h₁, h₂⟩
  exact ⟨h, by omega, by omega⟩

/-- The ordered pair of first moments is a second shared statistic. -/
@[expose]
def label (u : Word) : ZMod 19 × ZMod 19 := (moment u 1 1, moment u 1 2)

/-- A catalog at several levels, with full multiplier weights included. -/
@[expose]
def Bundle (ls : List (ZMod 19 × ZMod 19)) (n : ℕ) : Prop :=
  Catalog (fun u => Canonical u ∧ label u ∈ ls) mass n

theorem Window.single {x y len n : ℕ} (h : Window x y 0 len n) (hl : Level x y) :
    Bundle [(↑x, ↑y)] (scale x * n) := by
  obtain ⟨S, hs, hp, ht⟩ := h
  refine ⟨S, ?_, hp, ?_⟩
  · intro u hu
    obtain ⟨h₁, h₂, h₃, hx, hy⟩ := (hs u hu).1
    exact ⟨⟨h₁, h₂, h₃, by rw [hx, hy]; exact hl⟩, by simp [label, hx, hy]⟩
  rw [← ht, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [mass, (hs u hu).1.2.2.2.1]

theorem Bundle.cons {x : ZMod 19 × ZMod 19} {xs : List (ZMod 19 × ZMod 19)} {n m : ℕ}
    (h : Bundle [x] n) (h' : Bundle xs m) (hd : x ∉ xs) : Bundle (x :: xs) (n+m) := by
  refine Catalog.join h h' label ?_ ?_ ?_ ?_
  · intro u v hp
    rw [label, label, hp.linear, hp.linear]
  · intro u v hu hv he
    have he' := List.mem_singleton.mp hu.2
    exact hd (by rw [← he', he]; exact hv.2)
  · exact fun _ hu => ⟨hu.1, List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hu.2))⟩
  exact fun _ hu => ⟨hu.1, List.mem_cons.mpr (Or.inr hu.2)⟩

theorem Bundle.roster {xs : List (ZMod 19 × ZMod 19)}
    (h : Bundle xs 3216213000) : Roster := by
  obtain ⟨S, hs, hp, ht⟩ := h
  exact ⟨S, fun u hu => (hs u hu).1, hp, ht⟩

end ConductorDescent.Nineteen
