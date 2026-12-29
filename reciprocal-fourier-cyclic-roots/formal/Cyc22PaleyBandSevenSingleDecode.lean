module

public import Cyc22PaleyBandSevenSingleOrdered
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

theorem place_unique {b c : Bool} {S T S' T' : Keys}
    (hs : T.card < S.card) (hs' : T'.card < S'.card)
    (h : place b S T = place c S' T') : b = c ∧ S = S' ∧ T = T' := by
  have he := congrArg (fun U => keys U 0) h
  have ho := congrArg (fun U => keys U 1) h
  cases b <;> cases c <;> simp [place,pack_even,pack_odd] at he ho
  · exact ⟨rfl,he,ho⟩
  · rw [he,ho] at hs
    omega
  · rw [he,ho] at hs
    omega
  · exact ⟨rfl,ho,he⟩

variable {i j : Index} {K N L P : Keys} {y z : F} {b c d e : Bool}

theorem raw_holes (g : Carrier i K N) :
    (rawM i N ∪ rawN i N)ᶜ = Parity.code i := by
  rw [rawM_eq]
  ext x
  rw [Finset.mem_compl,Finset.mem_union,not_or,Finset.mem_compl,not_not,
    Finset.mem_union]
  constructor
  · exact fun h => h.1.resolve_right h.2
  · exact fun h => ⟨.inl h,fun hn => Finset.disjoint_left.mp (raw_disjoint g) h hn⟩

theorem raw_rows_unique (g : Carrier i K N) (g' : Carrier j L P)
    (h : place b (rawX i y K) {y} = place d (rawX j z L) {z}) :
    b = d ∧ y = z ∧ rawK i K = rawK j L := by
  have hs : ({y} : Keys).card < (rawX i y K).card := by
    rw [Finset.card_singleton,(raw_first g y).1]; decide
  have ht : ({z} : Keys).card < (rawX j z L).card := by
    rw [Finset.card_singleton,(raw_first g' z).1]; decide
  obtain ⟨hb,hx,hy⟩ := place_unique hs ht h
  have hy' := Finset.singleton_inj.mp hy
  subst z
  have he := congrArg (fun T : Keys => reflectKeys y (Tᶜ)) hx
  simp only [rawX,compl_compl,reflect_twice] at he
  exact ⟨hb,rfl,he⟩

theorem raw_columns_unique (g : Carrier i K N) (g' : Carrier j L P)
    (h : place c (rawM i N) (rawN i N) = place e (rawM j P) (rawN j P)) :
    c = e ∧ i = j ∧ N = P := by
  have hs := raw_second g
  have ht := raw_second g'
  have hn : (rawN i N).card < (rawM i N).card := by omega
  have hp : (rawN j P).card < (rawM j P).card := by omega
  obtain ⟨hc,hM,hN⟩ := place_unique hn hp h
  have hij : i = j := by
    apply Parity.code_inj
    rw [← raw_holes g,← raw_holes g',hM,hN]
  subst j
  refine ⟨hc,rfl,?_⟩
  ext x
  rw [← rawN_mem i N x,hN,rawN_mem]

theorem ordered_unique (g : Carrier i K N) (g' : Carrier j L P)
    (h : ordered i y b c K N = ordered j z d e L P) :
    i = j ∧ y = z ∧ b = d ∧ c = e ∧ K = L ∧ N = P := by
  obtain ⟨hb,hy,hk⟩ := raw_rows_unique g g' (congrArg Prod.fst h)
  obtain ⟨hc,hi,hn⟩ := raw_columns_unique g g' (congrArg Prod.snd h)
  subst j
  refine ⟨rfl,hy,hb,hc,?_,hn⟩
  rw [← freq_raw i K,hk,freq_raw]

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
