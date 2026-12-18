module

public import ConductorDescent.SmallNorm.FibreEncoding

/-!
# Symmetries of the projected inventories

A free triple may be rotated by changing its representative.
Two identical triples may be exchanged, together with their
representatives. Both operations preserve the actual word as
well as the distinguished initial symbol.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

open Boundary

variable {k j r : ℕ} {t : Fin 18} {H : ℕ → ℂ} {U : Fin 10 → ℂ} {W : Fin 10 → ℕ}

/-- For r < 3, subtract r modulo three from each residue in class j. -/
@[expose]
def turn (j r x : ℕ) : ℕ := if x / 3 = j then 3 * j + (x + 3 - r) % 3 else x

/-- Exchange the names of two adjacent classes. -/
@[expose]
def exchange (j i : ℕ) : ℕ := if i = j then j - 1 else if i = j - 1 then j else i

/-- Exchange adjacent classes, retaining the residue within the class. -/
@[expose]
def switch (j x : ℕ) : ℕ := 3 * exchange j (x / 3) + x % 3

private theorem turns : ∀ t : Fin 18, ∀ i : Fin 4, (seed t).rotate.testBit i.val = true →
    ∀ c : Fin 3, (shape t).map (turn i.val c.val) = shape t ∧
      turn i.val c.val (seed t).head = (seed t).head := by decide +kernel

private theorem switches : ∀ t : Fin 18, ∀ i : Fin 4, (seed t).repeated.testBit i.val = true →
    0 < i.val ∧ i.val < (seed t).groups ∧ (shape t).map (switch i.val) = shape t ∧
      switch i.val (seed t).head = (seed t).head := by decide +kernel

theorem Encoding.turn (a : Encoding k t U W H) (dvd : 3 ∣ k) (hj : j < 4) (hr : r < 3)
    (free : (seed t).rotate.testBit j = true) :
    ∃ K, Encoding k t U (turn j r ∘ W) K := by
  let K (i : ℕ) := if i = j then H i * root 3 ^ r else H i
  have cube (i : ℕ) : K i ^ 3 = H i ^ 3 := by
    by_cases h : i = j
    · simp [K, h, mul_pow, period_cube]
    simp [K, h]
  have b := a.bases
  have bs : Bases k (seed t).groups K := by
    refine ⟨b.odd, b.pos, b.bound, ?_, fun i l hi hl eq => ?_⟩
    · intro i hi
      have u := b.root i hi
      by_cases h : i = j
      · have v : (root 3 ^ r) ^ k = 1 := letter_of_dvd dvd (period_cube r)
        change K i ^ k = 1
        rw [show K i = H i * root 3 ^ r by simp [K, h], mul_pow, v, mul_one]
        exact u
      simpa [K, h] using u
    rw [cube, cube] at eq
    exact b.separate i l hi hl eq
  obtain ⟨bag, head⟩ := turns t ⟨j, hj⟩ free ⟨r, hr⟩
  refine ⟨K, a.rename bs bag head ?_⟩
  intro x
  by_cases h : x / 3 = j
  · simp only [letter, Fibre.turn, h, ite_true,
      show (3 * j + (x + 3 - r) % 3) / 3 = j by omega, K, mul_assoc, ← pow_add]
    rw [period (r + _), show (r + (3 * j + (x + 3 - r) % 3) % 3) % 3 = x % 3 by omega]
  simp [letter, Fibre.turn, K, h]

theorem Encoding.switch (a : Encoding k t U W H) (hj : j < 4)
    (rep : (seed t).repeated.testBit j = true) :
    0 < j ∧ ∃ K, Encoding k t U (switch j ∘ W) K := by
  obtain ⟨pos, low, bag, head⟩ := switches t ⟨j, hj⟩ rep
  have invol (i : ℕ) : exchange j (exchange j i) = i := by
    unfold exchange
    split_ifs <;> omega
  have bound (i : ℕ) (hi : i < (seed t).groups) : exchange j i < (seed t).groups := by
    unfold exchange
    split_ifs <;> omega
  have b := a.bases
  have bs : Bases k (seed t).groups (H ∘ exchange j) := by
    refine ⟨b.odd, b.pos, b.bound, fun i hi => b.root _ (bound i hi), ?_⟩
    intro i l hi hl eq
    have same := b.separate _ _ (bound i hi) (bound l hl) eq
    rw [← invol i, ← invol l, same]
  refine ⟨pos, _, a.rename bs bag head ?_⟩
  intro x
  simp only [letter, Fibre.switch, Function.comp_apply,
    show (3 * exchange j (x / 3) + x % 3) / 3 = exchange j (x / 3) by omega,
    show (3 * exchange j (x / 3) + x % 3) % 3 = x % 3 by omega, invol]

end ConductorDescent.SmallNorm.Time.Ten.Fibre
