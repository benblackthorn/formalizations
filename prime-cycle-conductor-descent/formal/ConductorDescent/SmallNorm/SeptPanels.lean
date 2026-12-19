module

public import ConductorDescent.SmallNorm.SeptPacking

/-!
# Choosing the same generator and reflection

The least score occurs among the four nonidentity rotations
and, independently in the dihedral case, among the five
reflections. Complementary columns give equal scores at each
physical lag, so the second row tests the same choice.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

variable {d : Bool} {g h : Action d} {v w : ℕ} {i : Fin 9}
  {a b c e : Fin 9 → ℕ}

/-- The rotation has least score, as does the reflection in dihedral time. -/
@[expose]
def Chosen (v : ℕ) (g : Action d) : Prop :=
  score v (g.val % 4) = rotationScore v ∧
    (d = true → score v (4 + g.val / 4) = reflectionScore v)

private theorem rotation (v : ℕ) : ∃ i : Fin 9, i.val < 4 ∧ score v i.val = rotationScore v := by
  simp only [rotationScore, NatOps.smaller_eq]
  rcases min_choice (min (score v 0) (score v 1)) (min (score v 2) (score v 3)) with a | a
  · rcases min_choice (score v 0) (score v 1) with b | b
    · exact ⟨0, by decide, (a.trans b).symm⟩
    exact ⟨1, by decide, (a.trans b).symm⟩
  rcases min_choice (score v 2) (score v 3) with b | b
  · exact ⟨2, by decide, (a.trans b).symm⟩
  exact ⟨3, by decide, (a.trans b).symm⟩

private theorem reflection (v : ℕ) :
    ∃ i : Fin 9, 4 ≤ i.val ∧ score v i.val = reflectionScore v := by
  simp only [reflectionScore, NatOps.smaller_eq]
  rcases min_choice (min (score v 4) (score v 5))
      (min (score v 6) (min (score v 7) (score v 8))) with a | a
  · rcases min_choice (score v 4) (score v 5) with b | b
    · exact ⟨4, by decide, (a.trans b).symm⟩
    exact ⟨5, by decide, (a.trans b).symm⟩
  rcases min_choice (score v 6) (min (score v 7) (score v 8)) with b | b
  · exact ⟨6, by decide, (a.trans b).symm⟩
  rcases min_choice (score v 7) (score v 8) with c | c
  · exact ⟨7, by decide, ((a.trans b).trans c).symm⟩
  exact ⟨8, by decide, ((a.trans b).trans c).symm⟩

private theorem rot_le (v : ℕ) (hi : i.val < 4) : rotationScore v ≤ score v i.val := by
  have eq : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases eq with h | h | h | h <;> rw [h, rotationScore] <;> simp [NatOps.smaller_eq, min_le_iff]

private theorem ref_le (v : ℕ) (hi : 4 ≤ i.val) : reflectionScore v ≤ score v i.val := by
  have eq : i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by omega
  rcases eq with h | h | h | h | h <;> rw [h, reflectionScore] <;> simp [NatOps.smaller_eq, min_le_iff]

theorem chosen (d : Bool) (v : ℕ) : ∃ g : Action d, Chosen v g := by
  obtain ⟨i, hi, h⟩ := rotation v
  cases d
  · exact ⟨⟨i, hi⟩, by simpa only [Nat.mod_eq_of_lt hi] using h, by simp⟩
  obtain ⟨j, hj, k⟩ := reflection v
  let g : Action true := ⟨i.val + 4 * (j.val - 4), by change _ < 20; omega⟩
  exact ⟨g, by rw [show g.val % 4 = i.val by dsimp [g]; omega]; exact h,
    fun _ => by rw [show 4 + g.val / 4 = j.val by dsimp [g]; omega]; exact k⟩

private theorem every (g : Action d) (i : Fin 9) : ∃ j, lag g j = i :=
  (by decide +kernel : ∀ d, ∀ g : Action d, ∀ i, ∃ j, lag g j = i) d g i

private theorem first (g : Action d) : (lag g 0).val = g.val % 4 :=
  (by decide +kernel : ∀ d, ∀ g : Action d, (lag g 0).val = g.val % 4) d g

private theorem fifth (g : Action d) (r : d = true) : (lag g 4).val = 4 + g.val / 4 :=
  (by decide +kernel : ∀ d, ∀ g : Action d, d = true → (lag g 4).val = 4 + g.val / 4) d g r

private theorem same_minima
    (eq : ∀ i : Fin 9, score v (lag g i).val = score w (lag h i).val) :
    rotationScore v ≤ rotationScore w ∧ reflectionScore v ≤ reflectionScore w := by
  constructor
  · obtain ⟨i, hi, he⟩ := rotation w
    obtain ⟨j, hj⟩ := every h i
    subst i
    rw [← he, ← eq]
    exact rot_le v ((lag_band g j).mpr ((lag_band h j).mp hi))
  obtain ⟨i, hi, he⟩ := reflection w
  obtain ⟨j, hj⟩ := every h i
  subst i
  rw [← he, ← eq]
  exact ref_le v (le_of_not_gt fun lt => hi.not_gt
    ((lag_band h j).mpr ((lag_band g j).mp lt)))

theorem Chosen.transfer (t : Chosen v g) (p : Columns v a b) (q : Columns w c e)
    (sum : view d g v + view d h w = both) : Chosen w h := by
  have eq := p.scores q g h sum
  have x := same_minima eq
  have y := same_minima (fun i => (eq i).symm)
  constructor
  · rw [← first h, ← eq, first g, t.1]
    exact le_antisymm x.1 y.1
  intro r
  rw [← fifth h r, ← eq, fifth g r, t.2 r]
  exact le_antisymm x.2 y.2

theorem panel {f : ℕ → Bool} (t : Chosen v g) (test : panels d v f = true) :
    f g = true := by
  have h := allBefore_get test (show g.val % 4 < 4 by omega)
  simp only [t.1, bne_self_eq_false, Bool.false_or] at h
  cases d
  · have hg : g.val < 4 := g.isLt
    simpa only [Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hg] using h
  · have hg : g.val < 20 := g.isLt
    simp only [ite_true] at h
    have k := allBefore_get h (show g.val / 4 < 5 by omega)
    simpa only [t.2 rfl, bne_self_eq_false, Bool.false_or, Nat.mod_add_div] using k

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
