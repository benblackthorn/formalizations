module

public import ConductorDescent.SmallNorm.FibreSymmetry

/-!
# Ordering the first occurrences

Among all encodings of a fixed word, take the least in the
order of the sites. A nonzero first residue in a free class
would admit a rotation decreasing the encoding. A later
duplicate class cannot appear before the previous one, by
exchanging their names.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

variable {k : ℕ} {t : Fin 18} {H : ℕ → ℂ} {U : Fin 10 → ℂ} {W : Fin 10 → ℕ}

theorem least_word (P : (Fin 10 → ℕ) → Prop) (someWord : ∃ W, P W)
    (n : ℕ) (low : n ≤ 10) : ∃ W, P W ∧
    ∀ V, P V → ∀ i : Fin 10, i.val < n → V i < W i →
      ∃ j : Fin 10, j.val < i.val ∧ W j < V j := by
  classical
  induction n with
  | zero =>
    obtain ⟨W, h⟩ := someWord
    exact ⟨W, h, fun _ _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨W, h, small⟩ := ih (by omega)
    let i : Fin 10 := ⟨n, by omega⟩
    let R (a : ℕ) := ∃ V, P V ∧ (∀ j : Fin 10, j.val < n → V j = W j) ∧ V i = a
    have ex : ∃ a, R a := ⟨_, W, h, fun _ _ => rfl, rfl⟩
    obtain ⟨V, p, same, val⟩ := Nat.find_spec ex
    refine ⟨V, p, ?_⟩
    intro Y py l hl smaller
    by_cases before : l.val < n
    · rw [same _ before] at smaller
      obtain ⟨j, hj, less⟩ := small Y py l before smaller
      exact ⟨j, hj, by rw [same j (hj.trans before)]; exact less⟩
    have li : l = i := Fin.ext (by change l.val = n; omega)
    subst l
    by_contra! no
    have matchEarlier (j : Fin 10) (hj : j.val < n) : Y j = W j := by
      have bound (u : Fin 10) (hu : u.val < n) : Y u ≤ W u := by
        rw [← same u hu]
        exact no u hu
      apply le_antisymm (bound j hj)
      by_contra! opposite
      obtain ⟨u, hu, lt⟩ := small Y py j hj opposite
      exact (bound u (hu.trans hj)).not_gt lt
    rw [val] at smaller
    exact (Nat.find_min' ex (m := Y i) ⟨Y, py, matchEarlier, rfl⟩).not_gt smaller

/-- Earlier use of a coset, as required for the two symmetry restrictions. -/
structure Ordered (t : Fin 18) (W : Fin 10 → ℕ) : Prop where
  residue : ∀ i, (seed t).rotate.testBit (W i / 3) = true → W i % 3 ≠ 0 →
    ∃ j : Fin 10, j.val < i.val ∧ W j / 3 = W i / 3
  previous : ∀ i, (seed t).repeated.testBit (W i / 3) = true →
    ∃ j : Fin 10, j.val < i.val ∧ W j / 3 = W i / 3 - 1

theorem ordered_of_least {V : Fin 10 → ℕ} {K : ℕ → ℂ} (enc : Encoding k t U V K)
    (dvd : 3 ∣ k) (small : ∀ Y, (∃ M, Encoding k t U Y M) → ∀ i : Fin 10, i.val < 10 →
      Y i < V i → ∃ j : Fin 10, j.val < i.val ∧ V j < Y j) :
    Ordered t V := by
  have bound (i : Fin 10) : V i / 3 < 4 := by
    have := enc.small i
    have := enc.bases.bound
    omega
  constructor
  · intro i free ne
    have e := enc.turn dvd (bound i) (Nat.mod_lt (V i) (by decide)) free
    have lt : turn (V i / 3) (V i % 3) (V i) < V i := by
      simp only [turn, ite_true]
      omega
    obtain ⟨j, hj, inc⟩ := small _ e i i.isLt lt
    refine ⟨j, hj, ?_⟩
    by_contra wrong
    simp [turn, wrong] at inc
  intro i rep
  obtain ⟨pos, e⟩ := enc.switch (bound i) rep
  have lt : switch (V i / 3) (V i) < V i := by
    simp only [switch, exchange, ite_true]
    omega
  obtain ⟨j, hj, inc⟩ := small _ e i i.isLt lt
  refine ⟨j, hj, ?_⟩
  simp only [Function.comp_apply, switch, exchange] at inc
  split_ifs at inc <;> omega

theorem ordered (a : Encoding k t U W H) (dvd : 3 ∣ k) :
    ∃ V K, Encoding k t U V K ∧ Ordered t V := by
  obtain ⟨V, ⟨K, enc⟩, small⟩ :=
    least_word (fun V => ∃ K, Encoding k t U V K) ⟨_, _, a⟩ 10 le_rfl
  exact ⟨V, K, enc, ordered_of_least enc dvd small⟩

end ConductorDescent.SmallNorm.Time.Ten.Fibre
