module

public import RFAffineEuler

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone

open Module LocalChart

namespace Patch

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L)
  {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Kernel coordinate of a patch assignment. -/
abbrev x (v : P.J → S) (k : P.K) := v (.inl k)

/-- Inverse variable of a patch assignment. -/
abbrev invs (v : P.J → S) (i : I) := v (.inr i)

/-- Critical equations on kernel directions together with the inverse equations. -/
noncomputable abbrev system (η : I → ℂ) (v : P.J → S) : P.J → S :=
  Sum.elim (fun k => form L η (P.invs v) (P.b k))
    (fun i => P.atCoords (P.x v) (L i) * P.invs v i - 1)

/-- Assignments solving all patch equations over the coefficient algebra. -/
abbrev Roots (η : I → ℂ) (A : Type*) [CommRing A] [Algebra ℂ A] :=
  {v : P.J → A // ∀ i, P.system η v i = 0}

omit [DecidableEq I] in
theorem system_iff (η : I → ℂ) (ht : ∑ i, η i = 0) (v : P.J → S) :
    (∀ i, P.system η v i = 0) ↔
      (∀ i, P.atCoords (P.x v) (L i) * P.invs v i = 1) ∧ form L η (P.invs v) = 0 := by
  constructor
  · intro hv
    have hu : ∀ i, P.atCoords (P.x v) (L i) * P.invs v i = 1 :=
      fun i => sub_eq_zero.mp (hv (.inr i))
    exact ⟨hu, (P.critical_iff η ht _ _ hu).mp fun k => hv (.inl k)⟩
  · rintro ⟨hu, hc⟩ (k | i)
    · exact (P.critical_iff η ht _ _ hu).mpr hc k
    · exact sub_eq_zero.mpr (hu i)

end Patch

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone
