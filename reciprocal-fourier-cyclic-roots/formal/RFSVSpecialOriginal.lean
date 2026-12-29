module

public import RFSVSpecialReadback

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

open Polynomial Koszul

universe u

/-- Retain only the common open, finite basis and readback data needed for specialisation.
This hides the two nested subalgebras used to construct the finite model. -/
structure PrincipalChart (R : Type*) [CommRing R] (A : Type u)
    [CommRing A] [Algebra R A] (P : Ideal A) where
  /-- Auxiliary algebra of the principal chart. -/
  B : Type u
  [ring : CommRing B]
  [action : Algebra R B]
  finite : Module.Finite R B
  /-- Rank specified for the free chart algebra. -/
  n : ℕ
  /-- Basis of the auxiliary algebra over the parameter ring. -/
  basis : Module.Basis (Fin n) R B
  /-- Element inverted in the original algebra of the principal chart. -/
  u : A
  /-- Element inverted in the auxiliary chart algebra. -/
  v : B
  marked : u ∉ P
  /-- Algebra equivalence between the two principal open presentations. -/
  e : Localization.Away u ≃ₐ[R] Localization.Away v
  same : e (openMap u u) = openMap v v
  observable : ∀ y : B, ∃ x : A, e (openMap u x) = openMap v y

attribute [instance] PrincipalChart.ring PrincipalChart.action

/-- Principal chart obtained from a free model at the marked prime. -/
noncomputable def chartOfFree (R : Type*) [CommRing R] {A : Type u}
    [CommRing A] [Algebra R A] (P : Ideal A) [P.IsPrime]
    (M : FreePrincipalModel R P) : PrincipalChart R A P := by
  refine @PrincipalChart.mk R _ A _ _ P (↥M.B) (inferInstanceAs (CommRing M.B))
    (inferInstanceAs (Algebra R M.B)) M.finite M.n M.basis M.u M.v M.marked M.e
    (M.readback M.u M.v M.same) ?_
  intro y
  obtain ⟨x, _, _, he⟩ := observed_by_original R P M y
  exact ⟨x, he⟩

section
variable {k : Type*} [Field k] {A : Type u} [CommRing A] [Algebra k[X] A] {P : Ideal A}

noncomputable instance chartConstants (M : PrincipalChart k[X] A P) : Algebra k M.B :=
  Algebra.compHom M.B (algebraMap k k[X])

instance chart_tower (M : PrincipalChart k[X] A P) : IsScalarTower k k[X] M.B :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

end

variable {k ι : Type*} [Field k] (F H : ι → MvPolynomial ι k)
  (p : ι → k) (hp : ∀ i, MvPolynomial.eval p (F i) = 0)
  (M : PrincipalChart k[X] (Total F H)
    (specialPoint F H p hp).asIdeal)

/-- Every integral observable is read by one original polynomial, uniform
in both the parameter and point. -/
theorem original_observable (y : M.B) :
    ∃ r : MvPolynomial ι k[X],
      M.e (openMap M.u (totalClass F H r)) = openMap M.v y ∧
      ∀ (ε : k) (q : ι → k) (hq : ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0)
        (β : AtLevel ε M.B →ₐ[k] k), Paired (A := Total F H) (B := M.B)
          (u := M.u) (v := M.v) ε M.e (levelEval F H ε q hq) β →
          β (reduceAt ε M.B y) = atParameter q ε r := by
  obtain ⟨x, he⟩ := M.observable y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨r, he, fun ε q hq β h => ?_⟩
  exact (h.value _ _ he).symm.trans (levelEval_mk F H ε q hq r)

/-- Nonvanishing in the original source gives the unique matched point
in the principal finite model. -/
theorem original_open :
    ∃ r : MvPolynomial ι k[X], totalClass F H r = M.u ∧ atParameter p 0 r ≠ 0 ∧
      ∀ (ε : k) (q : ι → k) (hq : ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0),
        atParameter q ε r ≠ 0 →
          ∃! β : AtLevel ε M.B →ₐ[k] k, Paired (A := Total F H) (B := M.B)
          (u := M.u) (v := M.v) ε M.e (levelEval F H ε q hq) β := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective M.u
  refine ⟨r, hr, ?_, fun ε q hq hne => ?_⟩
  · intro hz
    apply M.marked
    rw [← hr]
    exact (special_mem F H p hp r).mpr hz
  · have hu : levelEval F H ε q hq (reduceAt ε (Total F H) M.u) ≠ 0 := by
      rw [← hr]
      change levelEval F H ε q hq (levelClass F H ε r) ≠ 0
      rwa [levelEval_mk]
    obtain ⟨β, hβ⟩ := pair_exists (A := Total F H) (B := M.B)
      (u := M.u) (v := M.v) M.e _ hu
    exact ⟨β, hβ, fun β' hβ' => hβ'.unique_right hβ⟩

theorem original_mark :
    ∃ (hz : ∀ i, MvPolynomial.eval p (fixedRows F H 0 i) = 0)
      (β : AtLevel (0 : k) M.B →ₐ[k] k), Paired (A := Total F H) (B := M.B)
        (u := M.u) (v := M.v) (0 : k) M.e (levelEval F H 0 p hz) β := by
  have hz (i : ι) : MvPolynomial.eval p (fixedRows F H 0 i) = 0 := by
    simp [fixedRows, hp]
  obtain ⟨_, _, h₀, hr⟩ := original_open F H p hp M
  obtain ⟨β, hβ, _⟩ := hr 0 p hz h₀
  exact ⟨hz, β, hβ⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
