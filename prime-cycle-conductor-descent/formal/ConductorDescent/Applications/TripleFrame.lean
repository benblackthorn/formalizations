module

import ConductorDescent.Interval.Realization
public import ConductorDescent.Applications.TripleArc
public import ConductorDescent.Applications.MotionFrame
public import ConductorDescent.Applications.LiftingDigits

/-!
# From common differences to a motion

Equal fifth powers on a pentagon imply equal residue digits.
Consequently any height function of the low digit that respects
differences produces a frame on the original pair.
-/

public section

namespace ConductorDescent.Triples

open Motion

variable {ξ : ℂ} {g : ZMod 5 → ℤ} {u v : ResidueWord} {A B : CyclicTime 29 → ℂ}

private theorem low_eq (hξ : IsPrimitiveRoot ξ 25) {m n : ℕ}
    (h : (ξ ^ m) ^ 5 = (ξ ^ n) ^ 5) : (m : ZMod 5) = (n : ZMod 5) := by
  have hω : IsPrimitiveRoot (ξ ^ 5) 5 := hξ.pow (by decide) (by decide)
  have he : (ξ ^ 5) ^ m = (ξ ^ 5) ^ n := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 5 m, Nat.mul_comm 5 n, pow_mul, pow_mul]
    exact h
  apply ZMod.val_injective
  rw [ZMod.val_natCast, ZMod.val_natCast]
  exact hω.pow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (by rwa [← pow_eq_pow_mod _ hω.pow_eq_one, ← pow_eq_pow_mod _ hω.pow_eq_one])

private theorem partition {ι : Type*} {W : ι → ℂ} {H : ι → ℤ} {r : ℕ}
    (hξ : IsPrimitiveRoot ξ 25) (hs : SplitsIntoCycles r 5 W)
    (he : ∀ i, ∃ n : ℕ, W i = ξ ^ n ∧ H i = g n) : Partition r W H := by
  obtain ⟨c, hc, f, hf⟩ := hs
  have hω := Boundary.root_primitive 5 (by decide)
  obtain ⟨d, hd⟩ := Interval.index_roots hω
  let e := (Equiv.prodCongr (Equiv.refl (Fin r)) d).trans f
  have hw (i j) : W (e (i, j)) = c i * Boundary.root 5 ^ j.val := by
    change W (f (i, d j)) = _
    rw [hf, hd]
  have hx (i j) : W (e (i, j)) ^ 5 = c i ^ 5 := by
    rw [hw, mul_pow, ← pow_mul, mul_comm _ 5, pow_mul, hω.pow_eq_one, one_pow, mul_one]
  refine ⟨e, c, fun i => H (e (i, 0)), hc, fun i j => ⟨hw i j, ?_⟩⟩
  obtain ⟨m, hm, ha⟩ := he (e (i, j))
  obtain ⟨n, hn, hb⟩ := he (e (i, 0))
  change H (e (i, j)) = H (e (i, 0))
  rw [ha, hb]
  exact congrArg g (low_eq hξ (by rw [← hm, ← hn, hx, hx]))

private theorem row_lift (hg : g 0 = 0) (hu : IsResidueWord ξ A u) :
    ∀ i, ∃ n : ℕ, completedRow A i = ξ ^ n ∧ completed (g ∘ u) i = g n := by
  obtain ⟨e, he⟩ := hu
  rintro (_ | x)
  · exact ⟨0, (pow_zero _).symm, by rw [Nat.cast_zero, hg]; rfl⟩
  exact ⟨_, (he x).1, congrArg g (he x).2⟩

private theorem lag_lift (hξ : IsPrimitiveRoot ξ 25) (hg : g 0 = 0)
    (hu : IsResidueWord ξ A u) (hr : RespectsDifferences g u) (t : CyclicTime 29) :
    ∀ i, ∃ n : ℕ, completedRow (fun x => A x * star (A (x * t))) i = ξ ^ n ∧
      completed (difference (g ∘ u) t) i = g n := by
  obtain ⟨e, he⟩ := hu
  rintro (_ | x)
  · exact ⟨0, (pow_zero _).symm, by rw [Nat.cast_zero, hg]; rfl⟩
  refine ⟨(e x).val + 25 - (e (x * t)).val, ?_, ?_⟩
  · change A x * star (A (x * t)) = _
    rw [(he x).1, (he (x * t)).1, power_difference hξ]
  change g (u x) - g (u (x * t)) = _
  rw [← hr, (he x).2, (he (x * t)).2, cast_difference (by decide : 5 ∣ 25)]

theorem frame (hξ : IsPrimitiveRoot ξ 25)
    (hp : (A, B) ∈ normalizedPairs 25 (CyclicTime 29))
    (hu : IsResidueWord ξ A u) (hv : IsResidueWord ξ B v) (hg : g 0 = 0)
    (hr : RespectsDifferences g u) (hs : RespectsDifferences g v) :
    Frame A B (g ∘ u) (g ∘ v) 25 := by
  have h := split_of_normalized (n := 1) (r := 6)
    (by simp [CyclicTime, ZMod.card]) hp
  refine ⟨hp.1.1, hp.1.2.1,
    ⟨partition hξ h.2.2.1 (row_lift hg hu), partition hξ h.2.2.2.1 (row_lift hg hv)⟩,
    fun t ht => partition (g := g) hξ (h.2.2.2.2 t ht) ?_⟩
  rintro (i | j)
  · exact lag_lift hξ hg hu hr t i
  exact lag_lift hξ hg hv hs t j

end ConductorDescent.Triples
