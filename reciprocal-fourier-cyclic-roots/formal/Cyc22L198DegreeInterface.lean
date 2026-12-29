module

public import Cyc22L198ComparisonInterface
public import Cyc22EraseLiveBillGenericInterface

public section

namespace RF.CyclicRootRoles.At22.CompareAtlas
open scoped BigOperators Classical
open Cyc22.LengthInterface.Nonresonant (atlas)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread.Compare
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
  (Admissible)
theorem primitive : IsPrimitiveRoot zeta 22 := by
  simpa [zeta] using Complex.isPrimitiveRoot_exp 22 (by decide)

theorem nonzero_on_open (w : Weight) (h : MvPolynomial.eval w Audit.discriminant ≠ 0)
    (m : Mark) : w m ≠ 0 := by
  have properSet : ({m} : Finset Mark) ≠ Finset.univ := by
    intro eq
    have card := congrArg Finset.card eq
    change ({m} : Finset (ZMod 22 ⊕ ZMod 22)).card =
      (Finset.univ : Finset (ZMod 22 ⊕ ZMod 22)).card at card
    simp [ZMod.card] at card
  simpa only [Finset.sum_singleton] using
    (Audit.discr_iff w).mp h {m} (Finset.singleton_nonempty _) properSet

theorem transport (w : Weight) (total : balanced w) (nz : ∀ m, w m ≠ 0)
    (n : ℕ) (fin : Module.Finite ℂ (atlas zeta w))
    (price : Module.finrank ℂ (atlas zeta w) = n) : fibreLength w n := by
  obtain ⟨e⟩ := identify w total nz
  let : Module.Finite ℂ (atlas zeta w) := fin
  exact ⟨Module.Finite.of_surjective e.toLinearEquiv.toLinearMap e.surjective,
    e.toLinearEquiv.finrank_eq.symm.trans price⟩

end RF.CyclicRootRoles.At22.CompareAtlas
