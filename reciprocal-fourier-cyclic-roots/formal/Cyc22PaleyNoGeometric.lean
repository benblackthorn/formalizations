module

public import Cyc22PaleyFourWeight
public import Cyc22PaleyFifthNonzero
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem no_geometric_at_member {P : Keys} {c : F} (hp : P.card = 5) (hn : 0 ∉ P)
    (hc : c ∈ P) (h : Geometric P c) : False := by
  have hd : (P.erase c).card = 4 := by rw [Finset.card_erase_of_mem hc,hp]
  obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,he⟩ := Finset.card_eq_four.mp hd
  have hx : x ∈ P.erase c := by rw [he]; simp
  obtain ⟨hxc,hxp⟩ := Finset.mem_erase.mp hx
  have ht : x ≠ 0 := fun e => hn (e ▸ hxp)
  have hz := isolate_weight (D := P.erase c) (fun i => i*(i-c))
    (fun _ hk => erased_weight h hc hk) he hxy hxz hxw hyz hyw hzw
  exact (mul_ne_zero ht (sub_ne_zero.mpr hxc)) hz

/-- The first five positive signed moments obey a geometric recurrence. -/
abbrev SignedGeometric (P N : Keys) (c : F) : Prop :=
  ∀ k : ℕ, k < 4 → wordPower P N (k+2) = c * wordPower P N (k+1)

theorem signed_geom_read {P N : Keys} {c : F} (a : OneHole P N 0)
    (h : SignedGeometric P N c) : Geometric P c := by
  intro k hk
  have he := h k hk
  rw [wordPower_read a (k+1) (by omega),wordPower_read a k (by omega),
    mul_left_comm c] at he
  exact mul_left_cancel₀ (by decide : (2 : F) ≠ 0) he

theorem no_signed_geometric {P N : Keys} {c : F} (a : OneHole P N 0)
    (h : SignedGeometric P N c) : False := by
  have he := signed_geom_read a h
  by_cases h₀ : c = 0
  · have hz := he 3 (by decide)
    rw [h₀,zero_mul] at hz
    exact positive_fifth a.even a.zero_site hz
  have hh : c ∈ P ∪ N := by
    rw [a.all_but]
    exact Finset.mem_erase.mpr ⟨h₀,Finset.mem_univ _⟩
  rcases Finset.mem_union.mp hh with hp|hn
  · exact no_geometric_at_member a.even a.zero_site hp he
  · have hf : SignedGeometric N P c := by
      intro k hk
      rw [wordPower_flip P N,wordPower_flip P N,h k hk,mul_neg]
    exact no_geometric_at_member a.odd a.exchange.zero_site hn (signed_geom_read a.exchange hf)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
