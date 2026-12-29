module

public import RFT21CapCoordinates
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

public section

/- Match the stated signedBeta before extracting the numerical bound.
   The equality theorem still requires uniform rank on these very rows. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Cap
open Module
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem dimension_all :
    dim (rowRank (literal G)) ∅ Finset.univ = Fintype.card G := by
  rw [dim,Finset.empty_union,full,row_empty,Nat.sub_zero]

theorem read_signed :
    signed (Fintype.card G) (rowRank (literal G)) ∅ Finset.univ = signedBeta G := by
  have n : 0 < Fintype.card G := Fintype.card_pos
  have parity : (-1 : ℤ)^(Fintype.card G + 1) = (-1 : ℤ)^(Fintype.card G - 1) := by
    rw [show Fintype.card G + 1 = Fintype.card G - 1 + 2 by omega,pow_add]
    norm_num
  have all : (Finset.univ : Finset (Address G)).powerset = Finset.univ := by
    ext J
    simp
  rw [signed,dimension_all,parity,raw,all]
  simp only [Finset.empty_union]; rfl

theorem read_bound :
    bound (Finset.univ : Finset (Address G)).card (dim (rowRank (literal G)) ∅ Finset.univ) =
      (Nat.choose (2 * Fintype.card G - 2) (Fintype.card G - 1) : ℤ) := by
  have n : 0 < Fintype.card G := Fintype.card_pos
  have count : Fintype.card (Address G) = 2 * Fintype.card G := by
    change Fintype.card (G ⊕ AddChar G ℂ) = 2 * Fintype.card G
    rw [Fintype.card_sum,AddChar.card_eq,two_mul]
  rw [Finset.card_univ,count,dimension_all,bound,ite_eq_right (Nat.ne_of_gt n)]

theorem beta_bounds :
    0 ≤ signedBeta G ∧
    signedBeta G ≤ (Nat.choose (2 * Fintype.card G - 2) (Fintype.card G - 1) : ℤ) := by
  have out := interval (Fintype.card G) (literal_law G) Finset.univ ∅
    ⟨Sum.inl 0,Finset.mem_univ _⟩
  unfold conclusion at out
  rw [read_signed,read_bound] at out
  exact ⟨out.1,out.2.1⟩

theorem beta_uniform
    (u : ∀ J : Finset (G ⊕ AddChar G ℂ),
      rowRank (literal G) J = min (Fintype.card G) J.card) :
    signedBeta G = (Nat.choose (2 * Fintype.card G - 2) (Fintype.card G - 1) : ℤ) := by
  have out := interval (Fintype.card G) (literal_law G) Finset.univ ∅
    ⟨Sum.inl 0,Finset.mem_univ _⟩
  unfold conclusion at out
  rw [read_signed,read_bound] at out
  apply out.2.2
  intro J _
  rw [Finset.empty_union,row_empty,dimension_all,Nat.zero_add]
  exact u J

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Cap
