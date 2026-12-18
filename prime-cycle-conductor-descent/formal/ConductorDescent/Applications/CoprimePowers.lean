module

import ConductorDescent.Interval.Realization
public import ConductorDescent.Applications.SplitPairs
import ConductorDescent.Boundary.Roots

/-!
# Raising pentagons to powers prime to five

The power permutes the five roots in each pentagon. Conjugation
commutes with powers, so this also works on the corrected products.
-/

public section

namespace ConductorDescent

variable {r q : ℕ}

private theorem root_permutation (hq : q.Coprime 5) :
    ∃ e : ↥(roots 5) ≃ ↥(roots 5), ∀ z, (e z : ℂ) ^ q = z := by
  have hω := Boundary.root_primitive 5 (by decide)
  obtain ⟨a, ha⟩ := Interval.index_roots hω
  obtain ⟨b, hb⟩ := Interval.index_roots (hω.pow_of_coprime q hq)
  refine ⟨b.symm.trans a, ?_⟩
  intro z
  change (a (b.symm z) : ℂ) ^ q = z
  have he := hb (b.symm z)
  rw [b.apply_symm_apply] at he
  rw [ha, pow_right_comm, ← he]

/-- A power coprime to five permutes all the colors in each pentagon. -/
theorem power_pentagons {ι : Type*} {W : ι → ℂ} (hp : SplitsIntoCycles r 5 W)
    (hq : q.Coprime 5) : SplitsIntoCycles r 5 (fun x => W x ^ q) := by
  obtain ⟨e, he⟩ := root_permutation hq
  obtain ⟨c, hc, f, hf⟩ := hp
  refine ⟨fun i => c i ^ q, fun i => by rw [norm_pow, hc, one_pow],
    (Equiv.prodCongr (Equiv.refl _) e).trans f, ?_⟩
  intro i z
  change W (f (i, e z)) ^ q = _
  rw [hf, mul_pow, he]

variable {G : Type*}

private theorem complete_power (W : G → ℂ) (q : ℕ) :
    completedRow (fun x => W x ^ q) = fun x => completedRow W x ^ q := by
  funext x
  cases x with
  | none => exact (one_pow _).symm
  | some _ => rfl

variable [Group G]

private theorem correct_power (A B : G → ℂ) (t : G) (q : ℕ) :
    correctedList (fun x => A x ^ q) (fun x => B x ^ q) t =
      fun x => correctedList A B t x ^ q := by
  funext x
  rcases x with ((_ | i) | (_ | j))
  · exact (one_pow _).symm
  · exact (by rw [mul_pow, star_pow] :
      A i ^ q * star (A (i * t) ^ q) = (A i * star (A (i * t))) ^ q)
  · exact (one_pow _).symm
  · exact (by rw [mul_pow, star_pow] :
      B j ^ q * star (B (j * t) ^ q) = (B j * star (B (j * t))) ^ q)

/-- Common powers prime to five leave the splitting tests intact. -/
theorem SplitPair.power {A B : G → ℂ} (hp : SplitPair r A B)
    (hq : q.Coprime 5) : SplitPair r (fun x => A x ^ q) (fun x => B x ^ q) := by
  refine ⟨fun x => by rw [norm_pow, hp.1, one_pow],
    fun x => by rw [norm_pow, hp.2.1, one_pow], ?_, ?_, fun t ht => ?_⟩
  · rw [complete_power]
    exact power_pentagons hp.2.2.1 hq
  · rw [complete_power]
    exact power_pentagons hp.2.2.2.1 hq
  · rw [correct_power]
    exact power_pentagons (hp.2.2.2.2 t ht) hq

end ConductorDescent
