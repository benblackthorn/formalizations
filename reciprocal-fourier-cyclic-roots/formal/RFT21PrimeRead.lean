module

import RFT21CapRead
public import RFT21PrimeSpan

public section

/- The consequence for all labelled subsets. The printed implication
   keeps the cyclic binder even though prime cardinality suffices. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Prime
open Cap Module
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem basis_rank (hp : (Fintype.card G).Prime) (J : Finset (Address G))
    (hJ : J.card = Fintype.card G) : rowRank (literal G) J = Fintype.card G := by
  rw [rowRank,spanning G hp J hJ,finrank_top,(coordinates G).finrank_eq,Module.finrank_pi]

theorem uniform_rank (hp : (Fintype.card G).Prime) (J : Finset (Address G)) :
    rowRank (literal G) J = min (Fintype.card G) J.card := by
  have law := literal_law G
  have total : (Finset.univ : Finset (Address G)).card = 2 * Fintype.card G := by
    rw [Finset.card_univ]
    change Fintype.card (G ⊕ AddChar G ℂ) = 2 * Fintype.card G
    rw [Fintype.card_sum,AddChar.card_eq,two_mul]
  rcases le_total J.card (Fintype.card G) with small | large
  · obtain ⟨U,hju,_,hu⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ J) small (by omega)
    have all : J ∪ (U \ J) = U := by
      ext j
      constructor
      · intro h
        rcases Finset.mem_union.mp h with h | h
        · exact hju h
        · exact (Finset.mem_sdiff.mp h).1
      · intro h
        by_cases a : j ∈ J
        · exact Finset.mem_union.mpr (Or.inl a)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨h,a⟩))
    have span := dim_le law J (U \ J)
    rw [dim,all,basis_rank G hp U hu,Finset.card_sdiff_of_subset hju,hu] at span
    have cap := dim_le law ∅ J
    rw [dim,Finset.empty_union,row_empty,Nat.sub_zero] at cap
    rw [min_eq_right small]
    omega
  · obtain ⟨U,_,huj,hu⟩ := Finset.exists_subsuperset_card_eq
      (Finset.empty_subset J) (by simp) large
    have low := law.mono huj
    have high := law.mono (Finset.subset_univ J)
    rw [basis_rank G hp U hu] at low
    rw [full] at high
    rw [min_eq_left large]
    exact le_antisymm high low

theorem beta_prime (hp : (Fintype.card G).Prime) :
    signedBeta G = (Nat.choose (2 * Fintype.card G - 2) (Fintype.card G - 1) : ℤ) :=
  beta_uniform G (uniform_rank G hp)

end Prime
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
