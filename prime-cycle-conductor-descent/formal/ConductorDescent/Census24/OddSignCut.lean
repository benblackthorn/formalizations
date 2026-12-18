module

public import ConductorDescent.Census24.OddCoded

/-!
# A sign test on the two actual rows

Checking the two difference sets separately can rule out a
pair whose full symmetric palette has no compatible sign.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q k : ℕ} {xs : Slots q} {a b : List ℕ}

/-- A nonconstant sign on the occupied labels, preserving all seen differences. -/
@[expose]
def signCut (q k : ℕ) (a b : List ℕ) : Bool :=
  !k.testBit 0 && (a ++ b).any k.testBit &&
    respectsSet q k (0::a) && respectsSet q k (0::b)

private theorem respects_list (h : respectsSet q k (0::a) = true) (he : xs.map ZMod.val = a)
    [NeZero q] : Compatible xs (color k) := by
  apply compatible_of_set h
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hm
  · simp
  rw [← he]
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem hm)

theorem sign_cut [NeZero q] (hq : q.Coprime 5) (hc : Criterion 2)
    (h : signCut q k a b = true) : ¬ Printed q (a,b) := by
  rintro ⟨xs,ys,ht,ha,hb⟩
  change xs.map ZMod.val = a at ha
  change ys.map ZMod.val = b at hb
  simp only [signCut, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at h
  obtain ⟨⟨⟨hz,he⟩,h₁⟩,h₂⟩ := h
  have hh := (ht.candidate hq hc).signs (color k) (by simp [color,hz])
    (respects_list h₁ ha) (respects_list h₂ hb)
  rw [← ha, ← hb, ← List.map_append] at he
  obtain ⟨i,hi,he⟩ := he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  simpa [color,he] using hh x hx

end ConductorDescent.Census24.OddLabels
