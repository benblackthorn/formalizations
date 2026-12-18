module

public import ConductorDescent.Statements.Pairs
public import Mathlib.Data.Nat.Prime.Defs
import ConductorDescent.Applications.LagInventory
import ConductorDescent.Applications.RootPowers
import ConductorDescent.Applications.ShiftEnergy
import ConductorDescent.Applications.ShiftPrincipal
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Principal sums over a prime power

The directed counts at zero and one primitive prime-order digit give the
total energy four for the two changes of inventory. Both changes have
nonzero first moment. Each must therefore attain its minimum energy two.
-/

public section

namespace ConductorDescent

private theorem total_energy {G T : Type*} [Group G] [Fintype G] [AddCommGroup T]
    [DecidableEq T] [Fintype T] (e f : G → T) {d : T} (hd : d ≠ 0)
    (hlag : ∀ t, t ≠ 1 → lagExcess e d t + lagExcess f d t = -2) :
    (∑ z, inventoryChange e d z ^ 2) + (∑ z, inventoryChange f d z ^ 2) = 4 := by
  classical
  have hall (t : G) : lagExcess e d t + lagExcess f d t =
      (if t = 1 then 2 * ((Fintype.card G : ℤ) + 1) else 0) - 2 := by
    by_cases ht : t = 1
    · subst t
      simp [lagExcess, hd]
      ring
    · rw [hlag t ht, ite_eq_right ht, zero_sub]
  rw [inventory_energy, inventory_energy, ← mul_add, ← Finset.sum_add_distrib]
  simp_rw [hall]
  rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq', Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

private theorem exponent_residues {G : Type*} {k : ℕ} [NeZero k] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ k) {W : G → ℂ} (hw : IsRow k W) :
    ∃ e : G → ZMod k, ∀ x, W x = ζ ^ (e x).val := by
  obtain ⟨e, he⟩ := row_exponents hζ hw
  refine ⟨fun x => (e x).val, fun x => ?_⟩
  rw [ZMod.val_natCast_of_lt (e x).isLt, he]

/-- When the completed length is divisible by the prime, each principal
sum of a Legendre pair over a positive power of that prime is the negative
of a root in the same alphabet. -/
theorem prime_power_principals {G : Type*} [Group G] [Fintype G] {p n : ℕ}
    (hp : p.Prime) (hc : p ∣ Fintype.card G + 1) {A B : G → ℂ}
    (h : (A, B) ∈ legendrePairs (p ^ (n + 1)) G) :
    (∃ a ∈ roots (p ^ (n + 1)), rowSum A = -a) ∧
    (∃ b ∈ roots (p ^ (n + 1)), rowSum B = -b) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ := Complex.isPrimitiveRoot_exp (p ^ (n + 1)) (pow_ne_zero _ hp.ne_zero)
  obtain ⟨e, he⟩ := exponent_residues (W := A) hζ h.1
  obtain ⟨f, hf⟩ := exponent_residues (W := B) hζ h.2.1
  let d : ZMod (p ^ (n + 1)) := (p ^ n : ℕ)
  have hd : d ≠ 0 := by
    intro hz
    have hv : d.val = p ^ n :=
      ZMod.val_natCast_of_lt (pow_lt_pow_right₀ hp.one_lt (by omega))
    rw [hz, ZMod.val_zero] at hv
    exact (pow_ne_zero _ hp.ne_zero) hv.symm
  have hsize : ((Fintype.card G : ZMod (p ^ (n + 1))) + 1) * d = 0 := by
    unfold d
    rw [← Nat.cast_add_one, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, pow_succ']
    exact Nat.mul_dvd_mul_right hc _
  have htotal := total_energy e f hd (fun t ht => lag_excess_at_prime hp hζ h e f he hf ht)
  obtain ⟨ha, hA⟩ := principal_of_minimal_energy hζ e hd hsize
  obtain ⟨hb, hB⟩ := principal_of_minimal_energy hζ f hd hsize
  unfold rowSum
  simp_rw [he, hf]
  exact ⟨hA (by omega), hB (by omega)⟩

end ConductorDescent
