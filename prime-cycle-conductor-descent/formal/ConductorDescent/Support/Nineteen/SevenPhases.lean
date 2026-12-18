module

public import ConductorDescent.Support.Nineteen.BaseMarks
import ConductorDescent.Support.Nineteen.TwoPartitions
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Interval.NineteenShort
import ConductorDescent.Interval.NineteenConfinement
public import ConductorDescent.Interval.NineteenConservation
import ConductorDescent.Interval.Test

/-!
# Mixed lags and confinement to the fifth roots
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

open Interval.Nineteen (Layout Pair MixedLag)
open ConductorDescent.Interval

variable {k : ℕ} {t : Time} {A B : Row} {R : Lags}

theorem Pair_five (pair : Pair k A B) : 5 ∣ k := pair.least.symm ▸ Nat.minFac_dvd _

theorem InverseLags.mixed (layout : Layout k A B) (lags : InverseLags k A B R)
    (ht : 0 < number 7 (R t)) :
    number 5 (R t) = 1 ∧ number 7 (R t) = 5 := by
  have h := (lags.2.1 t (lags.ne ht)).packing
  exact (layout.short_forms h).resolve_left fun e => ht.ne' e.2.2

theorem InverseLags.confined (lags : InverseLags k A B R) (layout : Layout k A B)
    (mixed : UsesSeven R) : Seven k ∧ IsRow 35 A ∧ IsRow 35 B := by
  obtain ⟨t,ht⟩ := mixed
  have ne := lags.ne ht
  have pack := (lags.2.1 t ne).packing
  exact ⟨⟨layout.pair.odd.pos,Pair_five layout.pair,lags.divides ht⟩,
    layout.confines ⟨t,_,ne,pack,(lags.mixed layout ht).1⟩⟩

theorem InverseLags.four (lags : InverseLags k A B R) (layout : Layout k A B)
    (ht : 0 < number 7 (R t)) :
    (∀ c ∈ R t, c.1 = 5 → Base c) ∧
      imagesAt k 7 (R t) = 1 ::ₘ nonbasePhases k (R t) ∧
      (nonbasePhases k (R t)).card = 4 ∧
      ∀ z ∈ nonbasePhases k (R t), IsPrimitiveRoot z 5 := by
  obtain ⟨h,ha,hb⟩ := lags.confined layout ⟨t,ht⟩
  obtain ⟨one,five⟩ := lags.mixed layout ht
  have letters := letters_rowBag _ (corrected_row (P := (A,B)) ha hb t)
  have split := lags.2.1 t (lags.ne ht)
  have eight := (layout.mixed (lags.ne ht) split.packing one).2
  have two : 2 ≤ (rowBag (correctedList A B t)).count 1 := by
    have e := corrected_count 1 A B t
    simp only [powerCount,pow_one,Multiset.map_id'] at e
    omega
  have marked := h.marked letters split (layout.short_primes split.packing) one two eight
  exact ⟨marked.1,h.four letters split five marked.2⟩

end Order19

/-- Deleting seven preserves both row sums and makes the sum of the projected
heptagon phases zero. A mixed splitting has one base pentagon and one base
heptagon. The other four heptagons project to primitive fifth roots. -/
theorem seven_phases_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    J A → J B → ∀ R, InverseLags k A B R →
      rowSum (deletePrimary k 7 ∘ A) = -1 ∧ rowSum (deletePrimary k 7 ∘ B) = -1 ∧
      phaseTotal k 7 R id = 0 ∧
      ∀ t, 0 < number 7 (R t) →
        number 5 (R t) = 1 ∧ number 7 (R t) = 5 ∧
        (∀ c ∈ R t, c.1 = 5 → Base c) ∧
        (nonbasePhases k (R t)).card = 4 ∧
        ∀ z ∈ nonbasePhases k (R t), IsPrimitiveRoot z 5 := by
  intro k ho least A B pair a b R lags
  have h : Interval.Nineteen.Pair k A B := ⟨ho,least,size_time,pair⟩
  obtain ⟨layout⟩ := layout_of_rows h a b
  have ha := a.deleted ho.pos (Pair_five h) (by decide : Nat.Prime 7) (by decide)
  have hb := b.deleted ho.pos (Pair_five h) (by decide : Nat.Prime 7) (by decide)
  refine ⟨ha.sum,hb.sum,zero_phases h lags ha hb (by decide),?_⟩
  intro t ht
  obtain ⟨one,five⟩ := lags.mixed layout ht
  obtain ⟨base,_,four,prim⟩ := lags.four layout ht
  exact ⟨one,five,base,four,prim⟩

theorem seven_phases_at_nineteen_statement : SevenPhasesAtNineteen :=
  seven_phases_at_nineteen


/-- One mixed lag forces every projected ratio in either row to be a fifth root. -/
theorem projected_ratios_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    J A → J B → ∀ R, InverseLags k A B R → UsesSeven R →
      ∀ x y, deletePrimary k 7 (A x) * star (deletePrimary k 7 (A y)) ∈ roots 5 ∧
        deletePrimary k 7 (B x) * star (deletePrimary k 7 (B y)) ∈ roots 5 := by
  intro k ho least A B pair a b R lags mixed x y
  have h : Interval.Nineteen.Pair k A B := ⟨ho,least,size_time,pair⟩
  obtain ⟨layout⟩ := layout_of_rows h a b
  obtain ⟨del,ha,hb⟩ := lags.confined layout mixed
  exact ⟨letter_product_star (del.fifth (ha x)) (del.fifth (ha y)),
    letter_product_star (del.fifth (hb x)) (del.fifth (hb y))⟩

theorem projected_ratios_at_nineteen_statement : ProjectedRatiosAtNineteen :=
  projected_ratios_at_nineteen

end ConductorDescent.Statements
