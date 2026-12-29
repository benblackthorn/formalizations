module

public import BHP7JointRows
public import BHP7SixReadout

public section

/-! Literal integer left and right sides of the three joint tests. -/

namespace Butson.EightGap.Spin.JointRows

noncomputable section

/-- Joint row label consisting of one seed cell and one cyclotomic coefficient. -/
abbrev J := (Fin 6 × Fin 6) × Fin (Nat.totient 8)

/-- Convert the cell indices and a degree below four to a joint row label. -/
abbrev tagged (i j : Fin 6) (k : Fin 4) : J :=
  ((i, j), Octic.degrees k)

theorem coverJ (P : J → Prop)
    (h : ∀ i j : Fin 6, ∀ k : Fin 4, P (tagged i j k)) : ∀ x, P x := by
  intro x
  rcases x with ⟨⟨i, j⟩, z⟩
  have hz := h i j (Octic.degrees.symm z)
  unfold tagged at hz
  rw [Octic.degrees.apply_symm_apply] at hz
  exact hz

/-- Integer pivot data for the stacked equations at a chosen sign and scale. -/
structure Input (b : Bool) (r d : ℕ) (m : ℤ) where
  /-- Place the pivot and free coordinates among the 36 phase variables. -/
  e : (Fin r ⊕ Fin d) ≃ (Fin 6 × Fin 6)
  /-- The selected independent rows in the stacked coefficient system. -/
  ρ : Fin r → J
  /-- Proposed inverse numerator of the selected square pivot block. -/
  N : Matrix (Fin r) (Fin r) ℤ
  /-- Proposed numerators expressing the free columns through the pivot columns. -/
  T : Matrix (Fin r) (Fin d) ℤ

namespace Input

variable {b : Bool} {r d : ℕ} {m : ℤ}

/-- Entry of the inverse numerator times the selected pivot block. -/
abbrev pivotL (U : Input b r d m) (i j : Fin r) : ℤ :=
  ∑ k, U.N i k * Octic.joint Digits.Six.table b (U.ρ k) (Scaled.piv U.e j)

/-- Corresponding entry of the scalar matrix `mI`. -/
abbrev pivotR (m : ℤ) (i j : Fin r) : ℤ :=
  if i = j then m else 0

/-- Entry obtained by applying the inverse numerator to the selected free columns. -/
abbrev middleL (U : Input b r d m) (i : Fin r) (j : Fin d) : ℤ :=
  ∑ k, U.N i k * Octic.joint Digits.Six.table b (U.ρ k) (Scaled.free U.e j)

/-- Stored coefficient for comparison with the selected free-column product. -/
abbrev middleR (U : Input b r d m) (i : Fin r) (j : Fin d) : ℤ :=
  U.T i j

/-- Free-column entry in an arbitrary joint row multiplied by `m`. -/
abbrev schurL (U : Input b r d m) (x : J) (j : Fin d) : ℤ :=
  m * Octic.joint Digits.Six.table b x (Scaled.free U.e j)

/-- Reconstruction of a scaled free-column entry from the pivot columns. -/
abbrev schurR (U : Input b r d m) (x : J) (j : Fin d) : ℤ :=
  ∑ i, Octic.joint Digits.Six.table b x (Scaled.piv U.e i) * U.T i j

/-- Assemble the joint pivot identities from complete row comparisons. -/
def ticket (U : Input b r d m)
    (hp : ∀ i, RowCheck.Prefix U.pivotL (pivotR m) i r)
    (hm : ∀ i, RowCheck.Prefix U.middleL U.middleR i d)
    (hs : ∀ x, RowCheck.Prefix U.schurL U.schurR x d) :
    Digits.Six.JointTicket b r d m where
  e := U.e
  ρ := U.ρ
  N := U.N
  T := U.T
  pivot := RowCheck.rows U.pivotL (pivotR m) hp
  middle := RowCheck.rows U.middleL U.middleR hm
  schur := RowCheck.rows U.schurL U.schurR hs

end Input
end
end Butson.EightGap.Spin.JointRows
