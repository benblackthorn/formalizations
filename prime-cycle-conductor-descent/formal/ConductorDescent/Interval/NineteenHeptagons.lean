module

public import ConductorDescent.Interval.NineteenConfinement

/-!
# Histograms after taking seventh powers

Each pentagon contributes one of every fifth root, while each
heptagon contributes a multiple of seven. Both possible numbers
of pentagons have the same residue modulo seven.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {V : Quartet k A} {W : Quartet k B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ} {D S T U : Finset ℂ}
  {H : Display k A B} {J : Layout k A B}

private theorem digits (hk : 0 < k) (pack : Packing k X L)
    (short : ∀ p ∈ L, p = 5 ∨ p = 7) (roots : ∀ x ∈ X, x ^ 35 = 1) (hz : z ^ 5 = 1) :
    powerCount 7 z X % 7 = L.count 5 % 7 := by
  induction pack with
  | nil => simp [powerCount]
  | @cons p a Y L pp pd ha tail ih =>
    have eq := ih (fun r h => short r (List.mem_cons_of_mem _ h))
      (fun x hx => roots x (Multiset.mem_add.mpr (.inr hx)))
    rw [powerCount_add,List.count_cons]
    rcases short p (by simp) with rfl | rfl
    · have root : a ^ 35 = 1 := by
        apply roots
        apply Multiset.mem_add.mpr
        left
        exact cycle_mem pp (letter_ne_zero hk.ne' ha) rfl
      rw [count_coprime hk ha pp (by decide),← pow_mul,hz,root]
      norm_num
      omega
    rw [count_full pp (by decide)]
    norm_num
    split <;> omega

private theorem roots_of_count (high : powerCount 35 1 X = X.card) :
    ∀ x ∈ X, x ^ 35 = 1 := by
  have same : (X.map (· ^ 35)).count 1 = (X.map (· ^ 35)).card := by
    simpa only [powerCount,Multiset.card_map] using high
  intro x hx
  exact (Multiset.count_eq_card.mp same _ (Multiset.mem_map_of_mem _ hx)).symm

theorem Layout.power_counts (J : Layout k A B) (mixed : MixedLag k A B) (ne : t ≠ 1) :
    powerCount 7 1 (rowBag (correctedList A B t)) = 8 ∧
    ∀ z : ℂ, z ^ 5 = 1 → powerCount 7 z (rowBag (correctedList A B t)) % 7 = 1 := by
  obtain ⟨a,b⟩ := J.confines mixed
  have full := corrected_full a b J.pair.size t
  constructor
  · have := J.equal ne
    omega
  intro z hz
  obtain ⟨L,pack⟩ := J.pair.lag ne
  have roots := roots_of_count (full.trans (by rw [corrected_length,J.pair.size]))
  rw [digits J.pair.odd.pos pack (J.short_primes pack) roots hz]
  rcases J.short_forms pack with pure | both
  · rw [pure.2.1]
  rw [both.1]

omit [Group G] in
theorem Pentagons.power_counts (h : Pentagons k A) (hk : 0 < k)
    (size : Fintype.card G = 19) (a : IsRow 35 A) (hz : z ^ 5 = 1) :
    powerCount 7 z (rowBag (completedRow A)) = 4 := by
  have eq := balanced hk h.pack (by simp) z
  have full : powerCount 35 1 (rowBag (completedRow A)) = 20 := by
    rw [powerCount_row, Fintype.sum_option]
    simp [completedRow,show ∀ x, A x ^ 35 = 1 from a,size]
  rw [hz,full] at eq
  omega

end ConductorDescent.Interval.Nineteen
