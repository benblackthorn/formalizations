module

public import ConductorDescent.Interval.NineteenAxis
import ConductorDescent.SmallNorm.OutsideLabels

/-!
# Equal counts modulo five on the isolated labels

The argument applies to each splitting separately. In particular
the two inverse labels have the same count modulo five without
selecting compatible splittings at opposite lags.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {V : Quartet k A} {W : Quartet k B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ} {D S T U : Finset ℂ}
  {H : Display k A B}

private theorem bin (hk : k ≠ 0) (pack : Packing k X L)
    (miss : ¬ q ∣ 5) (all : ∀ u ∈ X, u ^ 5 ∈ D)
    (select : ∀ r ∈ L, ¬ r ∣ 5 → ∀ U, Band D r U → (z ∈ U ↔ r = q)) :
    ∃ i, powerCount 5 z X = L.count q + 5 * i := by
  induction pack with
  | nil => exact ⟨0,by simp [powerCount]⟩
  | @cons p a X L pp pd ha tail ih =>
    obtain ⟨i,eq⟩ := ih (fun x hx => all x (Multiset.mem_add.mpr (.inr hx)))
      (fun r hr => select r (List.mem_cons_of_mem _ hr))
    simp only [powerCount_add, eq, List.count_cons, beq_iff_eq]
    by_cases d : p ∣ 5
    · have diff : p ≠ q := by rintro rfl; exact miss d
      have := (Nat.prime_dvd_prime_iff_eq pp (by decide)).mp d
      rw [ite_eq_right diff]
      rcases count_collapsed pp d a z with zero | full
      · exact ⟨i,by omega⟩
      exact ⟨i+1,by omega⟩
    have cop := pp.coprime_iff_not_dvd.mpr d
    have pick := select p (by simp) d _ (Time.band hk pp cop ha le_self_add all)
    by_cases same : p = q
    · rw [count_projected (Nat.pos_of_ne_zero hk) ha pp cop (pick.mpr same), ite_eq_left same]
      exact ⟨i,by omega⟩
    have zero : powerCount 5 z (cycleBag p a) = 0 :=
      Multiset.count_eq_zero.mpr (fun mem => same (pick.mp (Multiset.mem_toFinset.mpr mem)))
    rw [zero, ite_eq_right same]
    exact ⟨i,by omega⟩

theorem Clean.residue (h : Clean H.support q z) (big : Major H q)
    (pack : Packing k (rowBag (correctedList A B t)) L) :
    powerCount 5 z (rowBag (correctedList A B t)) % 5 = L.count q % 5 := by
  have miss := prime_not_five big.prime (by have := big.large; omega)
  obtain ⟨i,eq⟩ := bin H.pair.hk pack miss (H.supported t)
    (fun _ hp miss _ b => h.unique big pack hp miss b)
  omega

end ConductorDescent.Interval.Nineteen
