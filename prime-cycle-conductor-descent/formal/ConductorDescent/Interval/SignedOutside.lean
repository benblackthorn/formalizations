module

public import ConductorDescent.Interval.SignedCore
import ConductorDescent.SmallNorm.OutsideLabels

/-!
# An outside prime gives every label on its axis

Project a putative outside cycle further by its own length. If the
result were nonidentity the two triangles and the singleton terms
could together cover at most eight occurrences.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k m r q : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {t : G} {z h : ℂ}

theorem Tile.cost_le (tile : Tile k A B t r z) (L : Layout k A) (R : Layout k B) :
    cost L R t (cycleBag r z) ≤ 2 * (L.s + R.s) := by
  obtain ⟨Y,eq⟩ := exists_add_of_le tile.sub
  have h := allowance L R t
  rw [eq,cost_add] at h
  omega

omit [Group G] in
theorem Layout.empty (L : Layout k A) (m : ℕ) (h : ℂ) (big : 11 ≤ r) :
    L.rails m r h = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨⟨i,j⟩,e,_⟩ := mem_image.mp hx
  have d : sizes L.p L.q i = r := (mem_filter.mp e).2.1
  have := L.allowed i
  omega

theorem Tile.base (tile : Tile k A B t r z) (L : Layout k A) (R : Layout k B)
    (hk : 0 < k) (least : 5 = k.minFac) (big : 11 ≤ r) : (z ^ 35) ^ r = 1 := by
  rw [← pow_mul]
  by_contra bad
  have good := nontrivial_ratio hk least (letter_pow tile.letter) bad
  have miss : z ^ r ∉ lines L R (35*r) r (z ^ (35*r)) := by
    simp [lines,L.empty _ _ big,R.empty _ _ big]
  have bound := tile.deficit hk (dvd_mul_right 35 r) (dvd_mul_left r 35) good miss
  have := tile.cost_le L R
  have := L.shape.one
  have := R.shape.one
  omega

/-- The nonidentity labels in a prime axis. -/
@[expose]
noncomputable def axis (r : ℕ) : Finset ℂ := (cycleBag r 1).toFinset.erase 1

theorem axis_mem (rp : r.Prime) : h ∈ axis r ↔ h ≠ 1 ∧ h ^ r = 1 := by
  simp only [axis,mem_erase,Multiset.mem_toFinset]
  exact and_congr_right fun _ =>
    ⟨fun m => (cycle_power rp m).trans (one_pow _),
      fun p => cycle_mem rp one_ne_zero (p.trans (one_pow _).symm)⟩

theorem axis_size (rp : r.Prime) : (axis r).card = r - 1 := by
  have mem : 1 ∈ (cycleBag r 1).toFinset :=
    Multiset.mem_toFinset.mpr (cycle_mem rp one_ne_zero rfl)
  rw [axis,card_erase_of_mem mem,Multiset.toFinset_card_of_nodup (full_block rp one_ne_zero).1,
    card_cycleBag]

theorem axis_good (rp : r.Prime) (big : 11 ≤ r) (mem : h ∈ axis r) : NontrivialRatio h := by
  obtain ⟨ne,e⟩ := (axis_mem rp).mp mem
  exact ratio_of_least rp.pos (by rw [rp.minFac_eq]; omega) e ne

theorem axis_inv (rp : r.Prime) (mem : h ∈ axis r) : h⁻¹ ∈ axis r := by
  obtain ⟨ne,e⟩ := (axis_mem rp).mp mem
  exact (axis_mem rp).mpr ⟨inv_ne_one.mpr ne,by rw [inv_pow,e,inv_one]⟩

theorem axis_unique (rp : r.Prime) (qp : q.Prime) (mem : h ∈ axis r) (e : h ^ q = 1) :
    q = r := by
  obtain ⟨ne,f⟩ := (axis_mem rp).mp mem
  by_contra diff
  exact ne (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    ((Nat.coprime_primes qp rp).mpr diff) (orderOf_dvd_of_pow_eq_one e)
    (orderOf_dvd_of_pow_eq_one f)))

theorem large_free (rp : r.Prime) (big : 11 ≤ r) : r.Coprime 35 := by
  have a : r.Coprime 5 := (Nat.coprime_primes rp (by decide)).mpr (by omega)
  have b : r.Coprime 7 := (Nat.coprime_primes rp (by decide)).mpr (by omega)
  exact a.mul_right b

theorem Tile.at_label (tile : Tile k A B t r z) (hk : 0 < k)
    (big : 11 ≤ r) (base : (z ^ 35) ^ r = 1) (mem : h ∈ axis r) :
    ∃ x ∈ cycleBag r z, x ^ 35 = h := by
  have hit := (projected_member hk tile.letter tile.prime
    (large_free tile.prime big)).mpr (((axis_mem tile.prime).mp mem).2.trans base.symm)
  exact Multiset.mem_map.mp (Multiset.mem_toFinset.mp hit)

end ConductorDescent.Interval.SignedEven
