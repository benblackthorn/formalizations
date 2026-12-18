module

public import ConductorDescent.Applications.PooledMatching
import ConductorDescent.Applications.PooledPermutation
import ConductorDescent.Applications.ProgressionExclusion
import ConductorDescent.Applications.ReflectedDouble

/-!
# None of the four surviving support patterns can occur

The first two patterns have a critical pair of product tables.
The third would require an unpaired block to be symmetric.
The last has incompatible progression equations, independently
of where the two repeated slots lie.
-/

public section

namespace ConductorDescent.Pooled

private theorem first : ¬ Occurs [0, 1, 3, 7, 22, 24] [0, 1, 7, 15, 15, 18] := by
  rintro ⟨_, _, _, _, _, p, hl, hr⟩
  exact no_four_ten p.split (by decide : 5 ∣ 5) p.root
    (hl.full p.left (by decide)) (hr.full p.right (by decide))

private theorem second : ¬ Occurs [0, 0, 1, 3, 8, 19] [0, 1, 3, 6, 8, 17] := by
  rintro ⟨_, _, _, _, _, p, hl, hr⟩
  exact no_five_nine p.split (by decide : 5 ∣ 5) p.root
    (hl.full p.left (by decide)) (hr.full p.right (by decide))

private theorem third : ¬ Occurs [0, 1, 5, 6, 22] [0, 3, 11, 14, 19, 20] := by
  rintro ⟨_, _, _, _, _, p, hl, hr⟩
  exact no_reflected_double (a := 2) p.normalized (by decide : 5 ∣ 5) p.root
    (hl.labels p.left p.root (by decide)) (hr.labels p.right p.root (by decide))

private theorem fourth : ¬ Occurs [0, 1, 2, 23, 24] [0, 7, 11, 14, 18] := by
  rintro ⟨_, _, _, _, _, p, hl, hr⟩
  exact no_progressions p.split p.root
    (hl.labels p.left p.root (by decide)) (hr.labels p.right p.root (by decide))

variable {A B : CyclicTime 29 → ℂ} {ζ : ℂ} {u v : Word} {x : List ℕ} {t : ℕ}

theorem Reading.excluded (h : Reading u v x t) (p : Presentation A B ζ u v) :
    (exceptions x).testBit t ≠ true := by
  intro he
  unfold exceptions at he
  split_ifs at he
  · next hx =>
    subst x
    exact first (h.matched_at p (by decide) (by decide) he)
  · next hx =>
    subst x
    exact second (h.matched_at p (by decide) (by decide) he)
  · next hx =>
    subst x
    exact third (h.matched_at p (by decide) (by decide) he)
  · next hx =>
    subst x
    exact fourth (h.matched_at p (by decide) (by decide) he)
  simp at he

end ConductorDescent.Pooled
