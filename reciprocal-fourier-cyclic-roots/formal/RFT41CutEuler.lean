module

public import RFT41CutForm

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)
  {A : Type*} [CommRing A] [Algebra ℂ A]

variable (hj : P.j ≠ d)

/-- The central Euler identity is an equality over the test algebra.
It applies to both special cuts and does not require a new inverse. -/
theorem central_euler (x : P.J → A)
    (hu : ∀ i : Old d, location P x (old L d i) * oldInv P d x i = 1) :
    adjusted P d hj (oldInv P d x) (P.invs x d) P.o +
      ∑ k, P.x x k * adjusted P d hj (oldInv P d x) (P.invs x d) (P.b k) =
      location P x (L d) * P.invs x d := by
  have h := (lower P d hj).euler (oldW P d hj) (P.x x) (oldInv P d x) hu
  rw [oldW, direction_total, map_zero] at h
  let D := oldForm P d hj (oldInv P d x)
  change D P.o + ∑ k, P.x x k * D (P.b k) = 0 at h
  let y := P.invs x d
  have hm (k : P.K) :
      P.x x k * (L d (P.b k) • y) = (L d (P.b k) • P.x x k) * y := by
    simp only [Algebra.smul_def]
    ring
  simp only [adjusted_apply, mul_add, Finset.sum_add_distrib]
  change D P.o + L d P.o • y +
    ((∑ k, P.x x k * D (P.b k)) + ∑ k, P.x x k * (L d (P.b k) • y)) =
      P.atCoords (P.x x) (L d) * y
  rw [add_add_add_comm, h, zero_add, P.at_apply, add_mul, Finset.sum_mul]
  rw [Algebra.smul_def (L d P.o) y]
  exact congrArg (algebraMap ℂ A (L d P.o) * y + ·) (Finset.sum_congr rfl fun k _ => hm k)

theorem full_zero (x : P.J → A)
    (hu : ∀ i : Old d, location P x (old L d i) * oldInv P d x i = 1)
    (hp : location P x (L d) * P.invs x d = 0)
    (hb : ∀ k, form L (direction P.j) (P.invs x) (P.b k) = 0) :
    adjusted P d hj (oldInv P d x) (P.invs x d) = 0 := by
  have ht (k : P.K) : adjusted P d hj (oldInv P d x) (P.invs x d) (P.b k) = 0 :=
    (adjusted_tangent P d hj x k).symm.trans (hb k)
  refine P.extend _ ?_ ht
  have he := central_euler P d hj x hu
  simpa only [ht, mul_zero, Finset.sum_const_zero, add_zero, hp] using he

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
