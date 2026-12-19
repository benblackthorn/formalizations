module

public import ConductorDescent.SmallNorm.SeptLookup
public import ConductorDescent.SmallNorm.FibreRank

/-!
# Agreement of the two tests

At a common key the two opposite orientations cannot both
match a one-sided decision. A prediction forces complementary
principal columns. A continuation carries the same orientation
to the next key.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

variable {s : Verdict} {u : FilterTable} {d : Bool}
  {m n a b c e f r p q k l g i j h z : ℕ} {x y : Bool}

private theorem agree (left : judge s u i h z p x = true)
    (right : judge s u i j z q y = true) (opp : h + j = 1) :
    p + q = both ∨ x = true ∧ y = true := by
  simp only [judge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    align] at left right
  split_ifs at left right <;> grind

private theorem aligned (opp : h + j = 1) (eq : p + q = both) :
    align h p = align j q := by
  unfold align
  split_ifs <;> omega

private theorem last_get (t : lastTest s d m p g h z k a b = true)
    (rc : Found m c false) (ac : separate a c = true) (bc : separate b c = true) :
    judge s s.third 2 h (z + (align h (view d g (delta p c)) <<< 324)) k false = true := by
  have v := allBefore_get t rc.1
  simpa only [rc.2, ac, bc, Bool.not_true, Bool.false_or] using v

private theorem middle_get (t : middleTest s d m p g h z k a = true)
    (rb : Found m b false) (ab : separate a b = true) :
    let v := z + (align h (view d g (delta p b)) <<< 162)
    judge s s.second 1 h v k (lastTest s d m p g h v k a b) = true := by
  have v := allBefore_get t rb.1
  simpa only [rb.2, ab, Bool.not_true, Bool.false_or] using v

private theorem continuation (left : middleTest s d m p g h z k a = true)
    (right : middleTest s d n q i j z l e = true) (opp : h + j = 1)
    (rb : Found m b false) (ab : separate a b = true)
    (rf : Found n f false) (ef : separate e f = true)
    (rc : Found m c false) (ac : separate a c = true) (bc : separate b c = true)
    (rr : Found n r false) (er : separate e r = true) (fr : separate f r = true)
    (second : view d g (delta p b) + view d i (delta q f) = both)
    (third : view d g (delta p c) + view d i (delta q r) = both) : k + l = both := by
  have x := middle_get left rb ab
  have y := middle_get right rf ef
  dsimp only at x y
  rw [aligned opp second] at x
  rcases agree x y opp with eq | ⟨a', b'⟩
  · exact eq
  have v := last_get a' rc ac bc
  have w := last_get b' rr er fr
  rw [aligned opp third] at v
  exact (agree v w opp).resolve_right (by simp)

/-- Both later matchings occur in the full list and all three
matchings have pairwise disjoint edge sets. -/
structure Triple (m a b c : ℕ) : Prop where
  second : Found m b false
  third : Found m c false
  ab : separate a b = true
  ac : separate a c = true
  bc : separate b c = true

theorem agreement (left : panelTest s d m p a g = true)
    (right : panelTest s d n q e i = true) (L : Triple m a b c) (R : Triple n e f r)
    (first : view d g (delta p a) + view d i (delta q e) = both)
    (second : view d g (delta p b) + view d i (delta q f) = both)
    (third : view d g (delta p c) + view d i (delta q r) = both) :
    view d g (pair 1 (loops p)) + view d i (pair 1 (loops q)) = both := by
  have v : both - view d g (delta p a) = view d i (delta q e) := by omega
  have w : both - view d i (delta q e) = view d g (delta p a) := by omega
  simp only [panelTest, Bool.and_eq_true, bne_iff_ne, v, w, NatOps.smaller_eq,
    min_comm (view d i (delta q e))] at left right
  have opp : (if view d g (delta p a) < view d i (delta q e) then 0 else 1) +
      (if view d i (delta q e) < view d g (delta p a) then 0 else 1) = 1 := by
    split_ifs <;> omega
  rcases agree left.2 right.2 opp with eq | ⟨a', b'⟩
  · exact eq
  exact continuation a' b' opp L.second L.ab R.second R.ab L.third L.ac L.bc
    R.third R.ac R.bc second third

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
