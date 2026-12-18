module

public import ConductorDescent.Interval.NineteenBands
import ConductorDescent.Interval.PowerImages

/-!
# The nonidentity labels on a long cycle

Most of these labels cannot occur on any possible seven-cycle.
Select them from the common support independently of the lag.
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

/-- A prime of at least eleven seen in a lag splitting. -/
structure Major (H : Display k A B) (q : ℕ) : Prop where
  large : 11 ≤ q
  occurs : ∃ (t : G) (L : List ℕ), Packing k (rowBag (correctedList A B t)) L ∧ q ∈ L

/-- All labels on the long subgroup except the identity. -/
@[expose]
noncomputable def ordinary (D : Finset ℂ) (q : ℕ) : Finset ℂ := (axis D q).erase 1

/-- Positions where a seven-cycle in the support can cross the long subgroup. -/
@[expose]
noncomputable def shared (D : Finset ℂ) (q : ℕ) : Finset ℂ :=
  (ordinary D q).filter fun z => ∃ T, Band D 7 T ∧ z ∈ T

/-- A nonidentity label isolated from the seven-cycles. -/
@[expose]
def Clean (D : Finset ℂ) (q : ℕ) (z : ℂ) : Prop :=
  z ∈ ordinary D q ∧ ∀ T, Band D 7 T → z ∉ T

theorem prime_not_five (pp : p.Prime) (lo : 7 ≤ p) : ¬ p ∣ 5 := fun dv => by
  have := (Nat.prime_dvd_prime_iff_eq pp (by decide)).mp dv
  omega

theorem Major.prime (h : Major H q) : q.Prime := by
  obtain ⟨_,_,pack,mem⟩ := h.occurs
  exact (pack.part mem).1

theorem Major.axis_band (h : Major H q) : Band H.support q (axis H.support q) := by
  obtain ⟨t,L,pack,mem⟩ := h.occurs
  have miss := prime_not_five h.prime (by have := h.large; omega)
  obtain ⟨T,b⟩ := pack.band H.pair.hk mem miss (H.supported t)
  rwa [← H.base_band pack mem h.large b]

theorem in_ordinary : z ∈ ordinary D q ↔ z ≠ 1 ∧ z ∈ D ∧ z ^ q = 1 := by
  simp only [ordinary, axis, mem_erase, mem_filter]

theorem Major.labels (h : Major H q) : (ordinary H.support q).card = q - 1 := by
  have one : (1 : ℂ) ∈ axis H.support q :=
    mem_filter.mpr ⟨mem_insert_self _ _,one_pow _⟩
  rw [ordinary,card_erase_of_mem one,h.axis_band.2.1]

theorem Clean.inverse (h : Clean H.support q z) : Clean H.support q z⁻¹ := by
  obtain ⟨ne,mem,eq⟩ := in_ordinary.mp h.1
  refine ⟨in_ordinary.mpr ⟨inv_ne_one.mpr ne, H.inverse mem,
    by rw [inv_pow,eq,inv_one]⟩, fun T b hz => ?_⟩
  exact h.2 _ (H.inverse_band b) (inverse_mem.mpr hz)

theorem Clean.unique (h : Clean H.support q z) (big : Major H q)
    (pack : Packing k (rowBag (correctedList A B t)) L)
    (mem : p ∈ L) (miss : ¬ p ∣ 5) (b : Band H.support p T) :
    z ∈ T ↔ p = q := by
  by_cases eq : p = 7
  · subst p
    exact iff_of_false (h.2 T b) (by have := big.large; omega)
  obtain ⟨pp,pd,_⟩ := pack.part mem
  have lo := H.pair.least.trans_le (Nat.minFac_le_of_dvd pp.two_le pd)
  have large : 11 ≤ p := by
    by_contra! low
    have := prime_to_sixteen pp lo (by omega)
    have ne : p ≠ 5 := by rintro rfl; exact miss (dvd_refl _)
    omega
  rw [H.base_band pack mem large b]
  obtain ⟨ne,ok,power⟩ := in_ordinary.mp h.1
  constructor
  · intro here
    by_contra diff
    exact ne (coprime_roots ((Nat.coprime_primes pp big.prime).mpr diff)
      (mem_filter.mp here).2 power)
  rintro rfl
  exact mem_filter.mpr ⟨ok,power⟩

end ConductorDescent.Interval.Nineteen
