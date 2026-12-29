module

public import Cyc22EraseWallLimits
public import Cyc22TinyCounts
public import Cyc22TinyLabels
public import Cyc22TinyDescent
public import Cyc22TinyPlaceRoot

public section

open Cyc22.Shared93 renaming cyclic → period

open scoped BigOperators

/- The small place argument is applied to arbitrary vectors of the
   original kernel. Neither primal nor dual exact support is assumed. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open scoped Classical

attribute [local irreducible] Receipt.rankTen

variable {q : ℂ} {A V : Finset G}

namespace Split.Tiny
open Cyc22Tiny11

theorem kernel_rows (hq : IsPrimitiveRoot q 22) {x : G → ℂ} (hx : x ∈ K q A V) :
    (∀ b t, ¬ marked V b t → vector x b t = 0) ∧
    (∀ b a, marked A b a → (∑ t, Cyc22Tiny11.Orbit.piece (q^12) (vector x) b a t) = 0) := by
  refine ⟨fun b t h => hx.1 (tag b (Picks.key t)) h,?_⟩
  intro b a ha
  let f : G → ℂ := fun i => phase q (tag b (Picks.key a)) i * x i
  have van : (∑ i : G, f i) = 0 := hx.2 (tag b (Picks.key a)) ha
  refine Eq.trans ?_ ((two_layers f).trans van)
  refine Finset.sum_congr rfl fun t _ => ?_
  cases b <;> simp [Cyc22Tiny11.Orbit.piece,vector,f,labelled hq]

theorem equal_kill {κ : Type} [Field κ] (P : Place κ) (hq : IsPrimitiveRoot q 22)
    (ca : A.card = 11) (cv : V.card = 11)
    (same : (paired A).card = (paired V).card) (few : (paired V).card ≤ 3) :
    K q A V = ⊥ := by
  have au := (Receipt.size_eleven ca).2.1
  have vu := (Receipt.size_eleven cv).2.1
  have lower := Picks.of_counts (two_bits V) (two_bits A) few same.symm.le
  have upper := Picks.of_counts (no_bits A) (no_bits V)
    ((au.trans same).le.trans few) ((au.trans same).trans vu.symm).le
  have inj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h
    change (a : ℂ) = (b : ℂ) at h
    exact Int.cast_injective h
  refine le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  by_contra nx
  obtain ⟨off,rows⟩ := kernel_rows hq hx
  exact vector_ne nx (Cyc22Tiny11.Orbit.inject P (Int.castRingHom ℂ) inj (Int.castRingHom κ)
    (q^12) (period hq) (nontrivial_key hq) (marked V) (marked A) lower upper
    (vector x) off rows)

end Split.Tiny

namespace Receipt

theorem unequal_repeats (hq : IsPrimitiveRoot q 22) (hit : (A,V) ∈ rankTen q) :
    (Split.paired A).card ≠ (Split.paired V).card := by
  intro same
  obtain ⟨_,_,ne,cross,rev,a,v⟩ := limits hq hit
  have few : (Split.paired V).card ≤ 3 := by
    rcases lt_or_gt_of_ne ne with h | h
    · have ma : minoritySize A ≤ 4 := Nat.le_of_lt_succ (lt_of_lt_of_le h v)
      exact Nat.le_of_lt_succ (lt_of_lt_of_le rev ma)
    · have mv : minoritySize V ≤ 4 := Nat.le_of_lt_succ (lt_of_lt_of_le h a)
      rw [← same]
      exact Nat.le_of_lt_succ (lt_of_lt_of_le cross mv)
  rw [ten_address hq,eleven_iff hq] at hit
  obtain ⟨ca,cv,_,rk⟩ := hit
  obtain ⟨P⟩ := Cyc22Tiny11.binary_place
  have z := Split.Tiny.equal_kill P hq ca cv same few
  have zero : dim q A V = 0 := by rw [dim,z]; simp
  have rr := read_rank q A V
  rw [rk,zero,cv] at rr
  exact (by decide : (10:ℕ) + 0 ≠ 11) rr

end Receipt
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
end
