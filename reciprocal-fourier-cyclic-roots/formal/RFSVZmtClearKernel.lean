module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Localization.Defs

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel

variable {A S : Type*} [CommRing A] [CommRing S]

/-- Clear one finite list in the marked stalk without using a parameter inverse. -/
theorem clear_generators (p : Ideal A) [p.IsPrime] (t : Finset A)
    (hz : ∀ x ∈ t, algebraMap A (Localization.AtPrime p) x = 0) :
    ∃ a : A, a ∉ p ∧ ∀ x ∈ t, a * x = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨1, p.primeCompl.one_mem, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert x t _ ih =>
    obtain ⟨a, ha, ht⟩ := ih (fun y hy => hz y (Finset.mem_insert_of_mem hy))
    obtain ⟨b, hb⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl
      (Localization.AtPrime p) x).mp (hz x (Finset.mem_insert_self _ _))
    refine ⟨a * b.val, p.primeCompl.mul_mem ha b.property, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hmem
    · rw [mul_assoc, hb, mul_zero]
    · rw [mul_comm a, mul_assoc, ht y hmem, mul_zero]

/-- One principal open around p identifies the actual ring with its image
in the marked stalk. No global torsion-free assumption on A is needed. -/
theorem kernel_open_atPrime [IsNoetherianRing A] (p : Ideal A) [p.IsPrime]
    (f : A →+* S) (hs : Function.Surjective f)
    (hk : ∀ x, f x = 0 → algebraMap A (Localization.AtPrime p) x = 0) :
    ∃ a : A, a ∉ p ∧ Function.Bijective (Localization.awayMap f a) := by
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (RingHom.ker f)
  obtain ⟨a, ha, hgen⟩ := clear_generators p t (by
    intro x hx
    apply hk
    apply RingHom.mem_ker.mp
    rw [← ht]
    exact Submodule.subset_span hx)
  have hle : RingHom.ker f ≤ LinearMap.ker (LinearMap.mulLeft A a) := by
    rw [← ht]
    exact Submodule.span_le.mpr (fun x hx => hgen x hx)
  refine ⟨a, ha, Localization.awayMap_injective_iff.mpr ?_,
    Localization.awayMap_surjective_iff.mpr ?_⟩
  · intro x hx
    have hx' : a * x = 0 := hle (RingHom.mem_ker.mpr hx)
    exact ⟨1, by rw [pow_one, hx']⟩
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, 0, by rw [pow_zero, one_mul]⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
