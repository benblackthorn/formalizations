module

import Cyc22PaleySixFieldNecessary
public import Cyc22PaleySevenFourRadius
import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence renaming FourRow → Tag

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

variable {U V : Shore} {q : C22ProjectiveRoot}

theorem row_read (p : (U,V) ∈ positiveSites q 7 8) (h : majority U = 4) :
    ∃ r : Tag, rows r = U := by
  have hu : U.card = 7 := (mem_shape.mp (Finset.mem_filter.mp p).1).1
  have ht := key_total U
  have hk := key_majority U
  have hf := (prescribed p h).2
  by_cases he : (keys U 0).card = 4
  · obtain ⟨k,l,hl,ho,he'⟩ := quartic_chart (by omega) he (turn_face hf)
    obtain ⟨i,hi,hj⟩ := choose_ray k hl
    refine ⟨(k,i,false),?_⟩
    change pack (outer k (fourRay i)) (SixField.inner k (fourRay i)) = U
    rw [← hi,← hj,← he',← ho,pack_keys]
  have ho : (keys U 1).card = 4 := by omega
  obtain ⟨k,l,hl,he',ho'⟩ := quartic_chart (by omega) ho hf
  obtain ⟨i,hi,hj⟩ := choose_ray k hl
  refine ⟨(k,i,true),?_⟩
  change pack (SixField.inner k (fourRay i)) (outer k (fourRay i)) = U
  rw [← hi,← hj,← he',← ho',pack_keys]

/-- Existence of signals on the outer and inner rows satisfying both column constraints. -/
abbrev Relation (q : C22ProjectiveRoot) (k l : F) (C D : Keys) :=
  ∃ A B : Signal, ChannelsAt q (outer k l) (SixField.inner k l) C D A B

theorem relation (p : (U,V) ∈ positiveSites q 7 8) {r : Tag} (h : rows r = U) :
    Relation q r.1 (fourRay r.2.1) (keys V 0) (keys V 1) := by
  have hu : U.card = 7 := (mem_shape.mp (Finset.mem_filter.mp p).1).1
  obtain ⟨A,B,g⟩ := physical_channels (q := q) (U := U) (V := V)
    (by rw [ordered_rank p,hu]; decide)
  rcases r with ⟨k,i,b⟩
  rw [← h] at g
  cases b <;> simp only [rows,chooseSide,pack_even,pack_odd] at g
  · exact ⟨A,B,g⟩
  exact ⟨B,A,g.swap⟩

/-- Uniqueness of the six-site partner of the indicated short pair. -/
abbrev WideLaw (q : C22ProjectiveRoot) : Prop :=
  ∀ {k l z d : F} {C : Keys}, l ≠ 0 → d ≠ 0 → C.card = 6 →
    Relation q k l C (shorter z d) → C = wide z d

/-- Existence of the relation for each nonzero pair of row and column scales. -/
abbrev ExistsLaw (q : C22ProjectiveRoot) : Prop :=
  ∀ (k z : F) {l d : F}, l ≠ 0 → d ≠ 0 →
    Relation q k l (wide z d) (shorter z d)

/-- The minority columns are the original two physical sites.
The same scaling is used on both signs. -/
theorem decode (law : WideLaw q) (p : (U,V) ∈ positiveSites q 7 8)
    (h : majority U = 4) : ∃ c : Tag × Tag, pair c = (U,V) := by
  obtain ⟨r,hr⟩ := row_read p h
  have hv : V.card = 8 := (mem_shape.mp (Finset.mem_filter.mp p).1).2
  have ht := key_total V
  have hk := key_majority V
  have hc := (prescribed p h).1
  obtain ⟨A,B,g⟩ := relation p hr
  by_cases he : (keys V 0).card = 6
  · obtain ⟨z,i,ho⟩ := pair_index (D := keys V 1) (by omega)
    rw [ho] at g
    have h₀ := law (k := r.1) (z := z) (four_ray_ne r.2.1) (four_ray_ne i)
      he ⟨A,B,g⟩
    refine ⟨(r,z,i,false),Prod.ext hr ?_⟩
    change pack (wide z (fourRay i)) (shorter z (fourRay i)) = V
    rw [← h₀,← ho,pack_keys]
  obtain ⟨z,i,h₀⟩ := pair_index (D := keys V 0) (by omega)
  rw [h₀] at g
  have ho : (keys V 1).card = 6 := by omega
  have h₁ := law (k := r.1) (z := z) (four_ray_ne r.2.1) (four_ray_ne i)
    ho ⟨A,-B,g.exchange⟩
  refine ⟨(r,z,i,true),Prod.ext hr ?_⟩
  change pack (shorter z (fourRay i)) (wide z (fourRay i)) = V
  rw [← h₀,← h₁,pack_keys]

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
