module

public import RFMonicSlot
public import RFSVRungsPrefix
public import Mathlib.Algebra.Polynomial.Monic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.MonicLadder

open Polynomial
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

variable {A ι : Type*} [CommRing A]

variable {d : ℕ}

/-- Monic polynomial substituted at the enumerated variable, zero past the last index. -/
noncomputable def word (e : Fin d ↪ ι) (p : ι → A[X]) (j : ℕ) : MvPolynomial ι A :=
  if hj : j < d then plug (p (e ⟨j, hj⟩)) (e ⟨j, hj⟩) else 0

theorem word_at (e : Fin d ↪ ι) (p : ι → A[X]) (j : ℕ) (hj : j < d) :
    word e p j = plug (p (e ⟨j, hj⟩)) (e ⟨j, hj⟩) := by
  rw [word, dite_eq_left hj]

theorem drop_earlier [DecidableEq ι] (a : A) (e : Fin d ↪ ι) (p : ι → A[X])
    (k : ℕ) (hk : k < d) :
    initialIdeal (MvPolynomial.C a) (word e p) k ≤
      RingHom.ker (freeSlot 0 (e ⟨k, hk⟩)
        (initialIdeal (MvPolynomial.C a) (word e p) k)) := by
  let I := initialIdeal (MvPolynomial.C a) (word e p) k
  have hi := initial_contains (MvPolynomial.C a) (word e p) k
  apply initial_le
  · rw [RingHom.mem_ker, slot_scalar, Ideal.Quotient.eq_zero_iff_mem.mpr hi.1, map_zero]
  · intro j hj
    have hjd := Nat.lt_trans hj hk
    have he : e ⟨j, hjd⟩ ≠ e ⟨k, hk⟩ := by
      intro h
      exact Nat.ne_of_lt hj (congrArg Fin.val (e.injective h))
    have hz : Ideal.Quotient.mk I (word e p j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hi.2 j hj)
    rw [word_at e p j hjd] at hz
    rw [RingHom.mem_ker, word_at e p j hjd, slot_old _ _ _ he, hz, map_zero]

/-- A monic polynomial is regular over every commutative ring,
including a quotient with zero divisors or nilpotents. -/
theorem next_regular (a : A) (e : Fin d ↪ ι) (p : ι → A[X]) (hp : ∀ i, (p i).Monic)
    (k : ℕ) (hk : k < d) (x : MvPolynomial ι A)
    (hx : word e p k * x ∈ initialIdeal (MvPolynomial.C a) (word e p) k) :
    x ∈ initialIdeal (MvPolynomial.C a) (word e p) k := by
  classical
  let I := initialIdeal (MvPolynomial.C a) (word e p) k
  let i := e ⟨k, hk⟩
  have hz := RingHom.mem_ker.mp (drop_earlier a e p k hk hx)
  rw [map_mul, word_at e p k hk, slot_new] at hz
  have he : freeSlot 0 i I x = 0 :=
    ((hp i).map ((Ideal.Quotient.mk I).comp MvPolynomial.C)).mul_right_eq_zero_iff.mp hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← slot_retract 0 i I, RingHom.comp_apply, he, map_zero]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.MonicLadder
