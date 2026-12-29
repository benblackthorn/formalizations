module

public import Cyc22TwelvePairRecover
public import Cyc22TwelvePairRows
public import Cyc22TwelveGapSigns

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace DoubleIndex
open Polynomial

theorem equal_level {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : chi x = chi y) : x^5 = y^5 := by
  by_contra hn
  rcases fifth hx with h | h <;> rcases fifth hy with k | k
    <;> first | exact hn (h.trans k.symm) | norm_num [chi,h,k,up_one,up_neg_one] at he

theorem level_bound (u s : K) (D : Finset K)
    (hs : ∀ x ∈ D, (x-u)^5 = s) : D.card ≤ 5 := by
  let P := Gap.eta u - C s
  have hp : P.natDegree ≤ 5 :=
    (natDegree_sub_le _ _).trans (max_le (Gap.eta_degree _).le
      (by rw [natDegree_C]; decide))
  have hn : P ≠ 0 := by
    intro h
    have he : Gap.eta u = C s := sub_eq_zero.mp h
    have hh := congrArg Polynomial.natDegree he
    rw [Gap.eta_degree,natDegree_C] at hh
    omega
  refine Gap.root_limit D hp hn ?_
  intro x hx
  rw [show P = Gap.eta u - C s by rfl,eval_sub,Gap.eta_at,eval_C,hs x hx,sub_self]

variable {V : Shore} (c : ColumnFrame V)

theorem erasure_bound {b : Fin 2} (hb : colour c b) (e : Fin 2) :
    (keys V e).card ≤ 6 := by
  have hu := both_parities c e
  let D := (keys V e).erase c.u
  have hD : D.card ≤ 5 := by
    by_cases hd : 0 < D.card
    · obtain ⟨y,hy⟩ := Finset.card_pos.mp hd
      have h (x : K) (hx : x ∈ D) : x ≠ c.u ∧ bit e = bit b * chi (x-c.u) := by
        obtain ⟨hn,hk⟩ := Finset.mem_erase.mp hx
        have hfull : x ∈ keys V 0 ∪ keys V 1 := by
          rcases bits e with rfl | rfl
          · exact Finset.mem_union.mpr (Or.inl hk)
          · exact Finset.mem_union.mpr (Or.inr hk)
        have hs : x ∈ c.singles := Finset.mem_erase.mpr ⟨hn,hfull⟩
        exact ⟨hn,((slot_sign c hs e).mp hk).trans (hb x hs)⟩
      have nb : bit b ≠ 0 := by rcases signed_bit b with h | h <;> simp [h]
      apply level_bound c.u ((y-c.u)^5)
      intro x hx
      exact equal_level (sub_ne_zero.mpr (h x hx).1) (sub_ne_zero.mpr (h y hy).1)
        (mul_left_cancel₀ nb ((h x hx).2.symm.trans (h y hy).2))
    · omega
  change ((keys V e).erase c.u).card ≤ 5 at hD
  rw [Finset.card_erase_of_mem hu] at hD
  omega

theorem col_width {b : Fin 2} (hb : colour c b) : majority V ≤ 6 := by
  have hm := key_majority V
  have he := erasure_bound c hb 0
  have ho := erasure_bound c hb 1
  omega

theorem exact_fits {U : Shore} (r : RowFrame U) (hr : r.omissions = agree)
    {b : Fin 2} (hb : colour c b) : Fits (U,V) := by
  have h7 := r.read_majority
  have h2 := row_doubles r hr
  have h6 := col_width c hb
  have h1 := c.read_double
  have h10 := c.read_total
  change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card
  omega

end DoubleIndex

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
