module

public import ConductorDescent.Applications.JointRows
public import ConductorDescent.Statements.CyclicPairs
import ConductorDescent.Applications.LabelBound
import ConductorDescent.Applications.DoubleTurn

/-!
# A finite alphabet test for arbitrary unit phases

If the simultaneous approximation gives zero velocity at every letter,
all letters already lie in a bounded root alphabet. Otherwise, move one
letter to one in two different ways, keeping all the old fifth roots.
Induction forces both resulting pairs to use only fifth roots. The
midpoint would then be a nonpure pair of tenth roots.
-/

public section

namespace ConductorDescent

variable {ι : Type*} [Fintype ι]

private noncomputable def outside (W : ι → ℂ) : Finset ι :=
  Finset.univ.filter fun x => W x ^ 5 ≠ 1

private theorem fewer_sites {S : Finset ℂ} {d : ℕ} {h : ℂ → ℝ}
    (ha : ShortAngles S d h) {W : ι → ℂ} {x : ι} (hx : h (W x ^ 5) ≠ 0)
    {t : ℝ} (ht : tilt 5 h t (W x) = 1) :
    (outside (tiltRow 5 h t W)).card < (outside W).card := by
  have hs : outside (tiltRow 5 h t W) ⊆ outside W := by
    intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => ?_⟩
    exact (Finset.mem_filter.mp hy).2 (by rw [tiltRow, ha.compatible.stationary he, he])
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset hs).mpr ⟨x, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => hx (by rw [he, ha.1])⟩
  · intro hm
    exact (Finset.mem_filter.mp hm).2 (by rw [tiltRow, ht, one_pow])

variable {G : Type*} [Group G] {r : ℕ}

/-- The split-pair test restricted to alphabets of order five times a
positive integer at most `4 ^ (r - 1)`. -/
@[expose]
def BoundedPentagons (G : Type*) [Group G] (r : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 4 ^ (r - 1) → ∀ A B : G → ℂ,
    SplitPair r A B → IsRow (5 * m) A → IsRow (5 * m) B → IsRow 5 A ∧ IsRow 5 B

private theorem apply_bound (hb : BoundedPentagons G r) {A B : G → ℂ}
    (hp : SplitPair r A B) {m : ℕ} (hm : 0 < m) (hle : m ≤ 4 ^ (r - 1))
    (he : IsRow (5 * m) (jointRow A B)) : IsRow 5 (jointRow A B) := by
  obtain ⟨ha, hc⟩ := joint_alphabet.mp he
  exact joint_alphabet.mpr (hb m hm hle A B hp ha hc)

/-- The bounded test suffices for all split pairs of unit complex rows
with at least two pentagons per completed row. -/
theorem pure_of_bounded {N : ℕ} [NeZero N] (hb : BoundedPentagons (CyclicTime N) r)
    (hr : 2 ≤ r) (hN : N + 1 = r * 5) {A B : CyclicTime N → ℂ} (hp : SplitPair r A B) :
    IsRow 5 A ∧ IsRow 5 B := by
  suffices ∀ n, ∀ U V : CyclicTime N → ℂ, SplitPair r U V → (outside (jointRow U V)).card = n →
      IsRow 5 (jointRow U V) from joint_alphabet.mp (this _ A B hp rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U V hUV hn
    obtain ⟨d, hd, hle, h, ha⟩ := hUV.cyclic_short_angles hN
    by_cases hf : ∀ x, h (jointRow U V x ^ 5) = 0
    · apply apply_bound hb hUV hd hle
      intro x
      have he := (ha.2 _ (joint_label U V x)).2 (by rw [norm_pow, hUV.joint_norm, one_pow])
      rw [hf, turn_zero, ← pow_mul] at he
      exact he.symm
    push Not at hf
    obtain ⟨x, hx⟩ := hf
    have smaller (t : ℝ) (ht : tilt 5 h t (jointRow U V x) = 1) :
        IsRow 5 (tiltRow 5 h t (jointRow U V)) := by
      have hl := fewer_sites ha hx ht
      rw [hn] at hl
      rw [← joint_tilt] at hl ⊢
      exact ih _ hl _ _ (hUV.move ha.compatible.rows t) rfl
    obtain ⟨s, t, hs, ht, hm⟩ := two_turns (hUV.joint_norm x) hx
    have h₁ := smaller s hs
    have h₂ := smaller t ht
    have hbnd : 2 ≤ 4 ^ (r - 1) := by
      have := Nat.pow_le_pow_right (n := 4) (by decide)
        (show 1 ≤ r - 1 by omega)
      omega
    have hmid := hUV.move ha.compatible.rows ((s + t) / 2)
    have he : IsRow (5 * 2)
        (jointRow (tiltRow 5 h ((s + t) / 2) U) (tiltRow 5 h ((s + t) / 2) V)) := by
      rw [joint_tilt]
      exact fun y => midpoint_tenth (h₁ y) (h₂ y)
    have hpur := apply_bound hb hmid (by decide) hbnd he
    rw [joint_tilt] at hpur
    have hc : tilt 5 h ((s + t) / 2) (jointRow U V x) ^ 5 = 1 := hpur x
    rw [hm] at hc
    norm_num at hc

end ConductorDescent
