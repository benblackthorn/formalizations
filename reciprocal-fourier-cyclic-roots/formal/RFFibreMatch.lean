module

public import RFFibrePair
public import RFSVSpecialModel

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open MvPolynomial Compactness
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

attribute [local instance] prime_at_char

variable {ι κ : Type*} {F : ι → MvPolynomial ι ℂ} {G : κ → MvPolynomial κ ℂ}

namespace Pair

variable (e : Pair F G) (p : solutions F) (q : solutions G)

/-- The forward point specializes at the first solution to the second. -/
abbrev Matches : Prop := baseChange G (atSolution F p) e.forward = scalar G q

theorem read_at (h : e.Matches p q) :
    (atSolution F p).comp e.pull.toAlgHom = atSolution G q := by
  apply ring_ext G
  rw [scalar_read G q]
  refine Eq.trans ?_ h
  apply Subtype.ext; funext i
  change atSolution F p (e.pull (cls G (X i))) = atSolution F p (e.forward.val i)
  rw [pull_cls, aeval_X]

theorem prime_match (h : e.Matches p q) :
    (charPoint (atSolution G q)).asIdeal =
      (charPoint (atSolution F p)).asIdeal.comap e.pull := by
  apply Ideal.ext
  intro r
  change atSolution G q r = 0 ↔ atSolution F p (e.pull r) = 0
  rw [← e.read_at p q h]; rfl

/-- Local algebra equivalence at two matching solutions. -/
noncomputable def localPull (h : e.Matches p q) :
    AtCharacter (atSolution G q) ≃ₐ[ℂ] AtCharacter (atSolution F p) :=
  Localization.localAlgEquiv _ _ e.pull (e.prime_match p q h)

theorem localPull_at (h : e.Matches p q) (r : CoordRing G) :
    e.localPull p q h (germ (atSolution G q) r) =
      germ (atSolution F p) (e.pull r) :=
  local_equiv_apply _ _ e.pull (e.prime_match p q h) r

end Pair

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
