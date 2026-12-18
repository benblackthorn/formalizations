module

public import ConductorDescent.Statements.PhaseFibre
import ConductorDescent.Boundary.Roots
import ConductorDescent.Results

/-!
# The size of a normalization fibre

The two phases act on a fixed normalized pair. The sums recover both multipliers.
Inverting the multipliers recovers precisely the pairs in the fibre.
-/

public section

namespace ConductorDescent

open Boundary

universe u

/-- The complex alphabet has precisely the displayed size. -/
theorem Interval.encard_roots {k : ℕ} (hk : 0 < k) : (roots k).encard = ↑k := by
  have he : roots k = ↑(Polynomial.nthRootsFinset k (1 : ℂ)) := by
    ext z
    exact (Polynomial.mem_nthRootsFinset hk 1).symm
  rw [he, Set.encard_coe_eq_coe_finsetCard, (root_primitive k hk.ne').card_nthRootsFinset]

/-- Each normalized pair accounts for exactly `k²` ordered pairs before normalization. -/
theorem normalization_fibres :
  ∀ (k : ℕ) (G : Type u) [Group G] [Fintype G], 0 < k → 1 < Fintype.card G →
    ∀ P ∈ normalizedPairs k G, (normalizationFibre k P).encard = ↑(k ^ 2) := by
  rintro k G _ _ hk n ⟨A, B⟩ ⟨⟨hA, hB, lags⟩, s, t⟩
  let f := fun z : ℂ × ℂ => (phase z.1 A, phase z.2 B)
  have inj : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ eq
    have left := congrArg rowSum (show phase a A = phase c A from congrArg Prod.fst eq)
    have right := congrArg rowSum (show phase b B = phase d B from congrArg Prod.snd eq)
    rw [rowSum_phase, rowSum_phase, s] at left
    rw [rowSum_phase, rowSum_phase, t] at right
    exact Prod.ext (by simpa using left) (by simpa using right)
  have image : normalizationFibre k (A, B) = f '' (roots k ×ˢ roots k) := by
    ext Q
    constructor
    · rintro ⟨_, a, ha, b, hb, eq⟩
      refine ⟨(a⁻¹, b⁻¹), ⟨(invPhase ⟨a, ha⟩).2, (invPhase ⟨b, hb⟩).2⟩, ?_⟩
      change (phase a⁻¹ A, phase b⁻¹ B) = Q
      have left : phase a Q.1 = A := congrArg Prod.fst eq
      have right : phase b Q.2 = B := congrArg Prod.snd eq
      rw [← left, ← right, undo_phase hk.ne' ha, undo_phase hk.ne' hb]
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      refine ⟨⟨phase_row a ha A hA, phase_row b hb B hB, ?_⟩,
        a⁻¹, (invPhase ⟨a, ha⟩).2, b⁻¹, (invPhase ⟨b, hb⟩).2, ?_⟩
      · intro x hx
        obtain ⟨u, v⟩ := phase_invariance k hk G n A B hA hB a ha b hb x
        exact (congrArg₂ (· + ·) u v).trans (lags x hx)
      · exact Prod.ext (undo_phase hk.ne' ha A) (undo_phase hk.ne' hb B)
  rw [image, inj.encard_image, Set.encard_prod, Interval.encard_roots hk, sq, Nat.cast_mul]

end ConductorDescent
