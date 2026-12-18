module

public import ConductorDescent.Basic.LabelSets
public import ConductorDescent.SmallNorm.FibreShapes
import ConductorDescent.Interval.TriangleLists

/-!
# Representatives of up to four distinct cosets

Keep the first representative equal to one. The other three
positions in the list of representatives are used only when
their cubes differ from all earlier cubes.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

open Boundary Finset ConductorDescent.Interval

variable {k m : ℕ} {a b c : ℂ}

private theorem basis (odd : Odd k) (pos : 1 ≤ m) (low : m ≤ 4)
    (first : 1 < m → a ∈ roots k ∧ a ^ 3 ≠ 1)
    (second : 2 < m → b ∈ roots k ∧ b ^ 3 ≠ 1 ∧ a ^ 3 ≠ b ^ 3)
    (third : 3 < m → c ∈ roots k ∧ c ^ 3 ≠ 1 ∧ a ^ 3 ≠ c ^ 3 ∧ b ^ 3 ≠ c ^ 3) :
    Bases k m (reps a b c) := by
  have one : (1 : ℂ) ∈ roots k := one_pow k
  refine ⟨odd, pos, low, ?_, ?_⟩
  · intro i hi
    unfold reps
    split_ifs
    · exact one
    · exact (first (by omega)).1
    · exact (second (by omega)).1
    exact (third (by omega)).1
  intro i j hi hj eq
  unfold reps at eq
  have x (h : 1 < m) := (first h).2
  have y (h : 2 < m) := (second h).2
  have z (h : 3 < m) := (third h).2
  split_ifs at eq <;> (try simp only [one_pow] at eq) <;> grind

theorem basis1 (odd : Odd k) : Bases k 1 (reps 1 1 1) :=
  basis odd le_rfl (by decide) (by omega) (by omega) (by omega)

theorem basis2 (odd : Odd k) (ha : a ∈ roots k) (na : a ^ 3 ≠ 1) :
    Bases k 2 (reps a 1 1) :=
  basis odd (by decide) (by decide) (fun _ => ⟨ha, na⟩) (by omega) (by omega)

theorem basis3 (odd : Odd k) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (na : a ^ 3 ≠ 1) (nb : b ^ 3 ≠ 1) (ab : a ^ 3 ≠ b ^ 3) :
    Bases k 3 (reps a b 1) :=
  basis odd (by decide) (by decide) (fun _ => ⟨ha, na⟩) (fun _ => ⟨hb, nb, ab⟩) (by omega)

theorem basis4 (odd : Odd k) (ha : a ∈ roots k) (hb : b ∈ roots k) (hc : c ∈ roots k)
    (na : a ^ 3 ≠ 1) (nb : b ^ 3 ≠ 1) (nc : c ^ 3 ≠ 1)
    (ab : a ^ 3 ≠ b ^ 3) (ac : a ^ 3 ≠ c ^ 3) (bc : b ^ 3 ≠ c ^ 3) :
    Bases k 4 (reps a b c) :=
  basis odd (by decide) le_rfl (fun _ => ⟨ha, na⟩) (fun _ => ⟨hb, nb, ab⟩)
    (fun _ => ⟨hc, nc, ac, bc⟩)

private theorem as_cycle (a : ℂ) : triple a = cycleBag 3 a := by
  rw [cycleBag, rowBag, show (univ : Finset (Fin 3)).val = 0 ::ₘ 1 ::ₘ {2} by decide]
  simp [triple]

theorem same_triple (odd : Odd k) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (same : a ^ 3 = b ^ 3) : triple a = triple b := by
  rw [as_cycle, as_cycle]
  apply Multiset.ext.mpr
  intro z
  rw [Triangles.cycle_multiplicity (by decide) (letter_ne_zero odd.pos.ne' ha),
    Triangles.cycle_multiplicity (by decide) (letter_ne_zero odd.pos.ne' hb), same]

theorem base_triple (odd : Odd k) (ha : a ∈ roots k) (same : a ^ 3 = 1) :
    triple a = triple 1 :=
  same_triple odd ha (one_pow _) (same.trans (one_pow _).symm)

private theorem interpret (H : ℕ → ℂ) (i : ℕ) :
    (trio i).map (letter H) = triple (H i) := by
  simp only [trio, Multiset.map_cons, Multiset.map_singleton, letter, triple]
  rw [show 3 * i / 3 = i by omega, show 3 * i % 3 = 0 by omega,
    show (3 * i + 1) / 3 = i by omega, show (3 * i + 1) % 3 = 1 by omega,
    show (3 * i + 2) / 3 = i by omega, show (3 * i + 2) % 3 = 2 by omega,
    pow_zero, mul_one, pow_one]

theorem interpret_three (a b c : ℂ) (i j l : ℕ) :
    (threeBag i j l).map (letter (reps a b c)) = 1 ::ₘ
      (triple (reps a b c i) + (triple (reps a b c j) + triple (reps a b c l))) := by
  simp only [threeBag, Multiset.map_cons, Multiset.map_add, interpret]
  rw [show letter (reps a b c) 0 = 1 by simp [letter, reps]]

theorem interpret_one (a b c : ℂ) (i r : ℕ) :
    (oneBag i r).map (letter (reps a b c)) = root 3 ::ₘ root 3 ^ 2 ::ₘ
      (triple (reps a b c i) + Multiset.replicate 5 (letter (reps a b c) r)) := by
  simp only [oneBag, Multiset.map_cons, Multiset.map_add, interpret, Multiset.map_replicate]
  rw [show letter (reps a b c) 1 = root 3 by simp [letter, reps],
    show letter (reps a b c) 2 = root 3 ^ 2 by simp [letter, reps]]

theorem interpret_two (a b c : ℂ) (i j : ℕ) :
    (twoBag i j).map (letter (reps a b c)) = Multiset.replicate 4 1 +
      (triple (reps a b c i) + triple (reps a b c j)) := by
  simp only [twoBag, Multiset.map_add, interpret, Multiset.map_replicate]
  rw [show letter (reps a b c) 0 = 1 by simp [letter, reps]]

end ConductorDescent.SmallNorm.Time.Ten.Fibre
