module

public import ConductorDescent.Interval.SevenSites.Reduce
public import ConductorDescent.Statements.SmallPrimes
import Mathlib.Tactic.FinCases

/-!
# Three possible shapes on seven sites
-/

public section

namespace ConductorDescent.Interval.SevenSites

private def size (s : Fin 3 → Bool) : ℕ := ∑ i, if s i then 1 else 0

private def shifts (s : Fin 3 → Bool) : Prop :=
  (∃ i j, ∀ k, (if s k then (1:ℤ) else 0) =
    movingHeights (size s) (Equiv.swap (i : Fin 3) j k)) ∧
    size s ≤ 3 ∧ (size s = 0 → ∀ k, s k = false)

private instance (s : Fin 3 → Bool) : Decidable (shifts s) := by unfold shifts; infer_instance

private theorem sort (s : Fin 3 → Bool) : shifts s := by
  have test : ∀ x y z : Bool, shifts ![x,y,z] := by decide +kernel
  have e : ![s 0,s 1,s 2] = s := by funext i; fin_cases i <;> rfl
  exact e ▸ test (s 0) (s 1) (s 2)

private def active (a : Line.Triple) (i : Fin 3) : Bool := decide (residue (a i) ≠ 0)

private theorem active_count (a : Line.Triple) : size (active a) = count a residue := by
  simp [size,active,count]

private theorem arranged {a : Line.Triple} {u : ℤ} (hu : u = 1 ∨ u = -1)
    (h : ∀ i, a i = u * (if active a i then (1:ℤ) else 0)) :
    MatchesTriple a (movingHeights (count a residue)) := by
  obtain ⟨i,j,hij⟩ := (sort (active a)).1
  rw [active_count] at hij
  refine ⟨Equiv.swap i j, ?_⟩
  rcases hu with rfl|rfl
  · left
    funext k
    rw [h k, one_mul, hij k]
    rfl
  right
  funext k
  rw [h k, neg_one_mul, hij k]
  rfl

variable {a b : Line.Triple} {t : ℤ}

private theorem shape_of_level (h : Restricted a b) (ht : Used a b t)
    (hn : residue t ≠ 0) (hu : t = 1 ∨ t = -1) {c : Line.Triple} (hc : ∀ i, Used a b (c i))
    {r : Digit} (hr : r = residue t ∨ r = -residue t) (lev : Level c residue r) :
    MatchesTriple c (movingHeights (count c residue)) := by
  have unit : center (residue t) r = 1 ∨ center (residue t) r = -1 := by
    rcases hr with rfl|rfl
    · exact .inl (center_at _ hn).1
    exact .inr (center_at _ hn).2
  have ok : t * center (residue t) r = 1 ∨ t * center (residue t) r = -1 := by
    rcases unit with e|e <;> rw [e] <;> rcases hu with rfl|rfl <;> decide
  apply arranged ok
  intro i
  have eq := recover h ht hn (hc i)
  by_cases x : residue (c i) = 0
  · rw [x,center_zero,mul_zero] at eq
    simpa only [active,x,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte,
      mul_zero] using eq
  rw [(lev i).resolve_left x] at eq
  simpa only [active,decide_eq_true x,↓reduceIte,mul_one] using eq

theorem three_shapes (h : Restricted a b)
    (prim : ∀ d : ℕ, (∀ i, (d : ℤ) ∣ a i) → (∀ i, (d : ℤ) ∣ b i) → d = 1) :
    ∃ k, 1 ≤ k ∧ k ≤ 3 ∧ MatchesTriple a (movingHeights k) ∧ MatchesTriple b (movingHeights k) := by
  obtain ⟨t, ht, hn, hu, ha, hb⟩ := pivot h prim
  obtain ⟨_, upper, zero⟩ := sort (active a)
  have eq := (reduce_pair h).1
  rw [active_count] at upper zero
  have pos : count a residue ≠ 0 := by
    intro bad
    have all (c) (hc : count c residue = 0) (i) : residue (c i) = 0 := by
      have emp := (sort (active c)).2.2 ((active_count c).trans hc) i
      simpa [active] using emp
    apply hn
    rcases ht with ⟨i,rfl⟩|⟨i,rfl⟩
    · cases i with
      | none => simp [residue]
      | some i => exact all a bad i
    cases i with
    | none => simp [residue]
    | some i => exact all b (eq.symm.trans bad) i
  refine ⟨_, by omega,upper,shape_of_level h ht hn hu (left_used _ _) (.inl rfl) ha, ?_⟩
  rw [eq]
  rcases hb with hb|hb
  · exact shape_of_level h ht hn hu (right_used _ _) (.inl rfl) hb
  exact shape_of_level h ht hn hu (right_used _ _) (.inr rfl) hb

end ConductorDescent.Interval.SevenSites
