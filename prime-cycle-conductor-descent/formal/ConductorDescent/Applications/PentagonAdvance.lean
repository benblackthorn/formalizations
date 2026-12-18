module

public import ConductorDescent.Applications.PentagonPartners

/-!
# Passing a possible pair to the next resolution

Suppose all admissible matches are reported. When two matching
children have parents displayed as partners, the children are
also displayed as partners after two independent translations.
-/

public section

namespace ConductorDescent.Pentagon.Grid

/-- A complete stage, including its character and address-width checks. -/
structure Stage.Verified (s : Stage) (out : List ℕ) : Prop where
  basis : s.Basis
  capacity : s.parents.length ≤ 2^address
  reported : ∀ x y, s.Admits x → s.Admits y → Scan.Match s.test x y → s.emit x ∈ out

theorem swap_match {T : Scan.Test} {x y : ℕ} (h : Scan.Match T x y) : Scan.Match T y x :=
  ⟨h.right.symm, h.left.symm, h.zone.symm, h.active.symm⟩

namespace Stage

variable {s : Stage} {out : List ℕ}

theorem verified {lo hi n : ℕ} (b : s.Basis) (hs : s.parents.length ≤ 2^address)
    (hw : Scan.Window s.test lo hi n out)
    (hc : ∃ S : Finset ℕ, S.card ≤ n ∧ ∀ x, s.Admits x → x ∈ S) : s.Verified out :=
  ⟨b, hs, fun _ _ hx hy hp => hw.covers hc hx hy hp⟩

theorem Verified.advance [NeZero s.q] [NeZero s.k] (h : s.Verified out)
    {turn : Prop} {F G : Frame s.q (2*s.k)} (ht : s.turn = true → turn) (hg : Matches turn F G)
    (hp : Partners s.past s.parents (parent F) (parent G)) :
    ∃ a b, Step a ∧ Step b ∧ Partners s.keyBits out (roll a F) (roll b G) := by
  obtain ⟨r, hr, t, hu, hF, hG, hj⟩ := hp
  obtain ⟨a, x, ha, hx, h₁, hv⟩ := oriented h.basis ht hg.left hr h.capacity hF
  obtain ⟨b, y, hb, hy, h₂, hw⟩ := oriented h.basis ht hg.right hu h.capacity hG
  have hh : Joined s.span s.past (s.source x) (s.source y) := by rw [hx, hy]; exact hj
  have hm := corresponding h.basis h₁ h₂ (hg.roll a b).linked hh
  exact ⟨a, b, ha, hb, s.emit x, h.reported x y hv hw hm,
    s.emit y, h.reported y x hw hv (swap_match hm), h₁.output, h₂.output,
    joined_output h.basis hm⟩

end Stage

end ConductorDescent.Pentagon.Grid
