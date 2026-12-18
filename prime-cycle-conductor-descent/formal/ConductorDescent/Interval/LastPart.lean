module

public import ConductorDescent.Interval.LastLengths
import ConductorDescent.Interval.PowerImages

/-!
# One selected cycle in a corrected list

A recorded cycle has at least seven distinct entries. All
its entries have the same label. Two common entries with a
second cycle force the prime lengths to coincide.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k : ℕ} {X : Multiset ℂ} {L : List ℕ} {z : ℂ}

/-- One cycle of a packing, together with the two divisibilities. -/
structure Part (k : ℕ) where
  /-- Length of the selected cycle. -/
  p : ℕ
  /-- Phase of the selected cycle. -/
  phase : ℂ
  prime : p.Prime
  divides : p ∣ k
  base : p ∣ 1001
  member : phase ∈ roots k

/-- The entries of a selected cycle. -/
@[expose]
noncomputable def Part.values (P : Part k) : Finset ℂ :=
  (cycleBag P.p P.phase).toFinset

/-- Its common label. -/
@[expose]
noncomputable def Part.label (P : Part k) : ℂ := P.phase ^ 1001

theorem pick (pack : Packing k X L) (rule : ∀ x ∈ L, x ∣ 1001) (hit : z ∈ X) :
    ∃ P : Part k, z ∈ P.values ∧ P.values ⊆ X.toFinset := by
  induction pack with
  | nil => simp at hit
  | @cons p a Y M pp d ha _ ih =>
    rcases Multiset.mem_add.mp hit with here | later
    · exact ⟨⟨p, a, pp, d, rule _ (by simp), ha⟩, Multiset.mem_toFinset.mpr here,
        fun _ h => Multiset.mem_toFinset.mpr
          (Multiset.mem_add.mpr (.inl (Multiset.mem_toFinset.mp h)))⟩
    obtain ⟨P, mem, sub⟩ := ih (fun r hr => rule _ (List.mem_cons_of_mem _ hr)) later
    exact ⟨P, mem, fun _ h => Multiset.mem_toFinset.mpr
      (Multiset.mem_add.mpr (.inr (Multiset.mem_toFinset.mp (sub h))))⟩

theorem Part.size (P : Part k) (hk : k ≠ 0) (least : 7 = k.minFac) : 7 ≤ P.values.card := by
  have distinct : (cycleBag P.p P.phase).Nodup :=
    Multiset.Nodup.map (cycle_entry_injective P.prime (letter_ne_zero hk P.member)) univ.nodup
  rw [values, Multiset.toFinset_card_of_nodup distinct, card_cycleBag]
  exact least ▸ Nat.minFac_le_of_dvd P.prime.two_le P.divides

theorem Part.power (P : Part k) (hz : z ∈ P.values) : z ^ P.p = P.phase ^ P.p :=
  cycle_power P.prime (Multiset.mem_toFinset.mp hz)

theorem Part.common (P : Part k) (hz : z ∈ P.values) : z ^ 1001 = P.label := by
  obtain ⟨u, eq⟩ := P.base
  rw [label, eq, pow_mul, pow_mul, P.power hz]

theorem Part.meet (P Q : Part k) (many : 1 < (P.values ∩ Q.values).card) : P.p = Q.p := by
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp many
  obtain ⟨l, r⟩ := mem_inter.mp hx
  obtain ⟨s, t⟩ := mem_inter.mp hy
  by_contra diff
  exact ne (equal_powers ((Nat.coprime_primes P.prime Q.prime).mpr diff) P.prime.pos
    ((P.power l).trans (P.power s).symm) ((Q.power r).trans (Q.power t).symm))

end ConductorDescent.Interval.Last
