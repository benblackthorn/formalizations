module

public import ConductorDescent.Interval.NineteenConfined
public import ConductorDescent.Interval.NineteenMixed
import ConductorDescent.Interval.StrictRatios
import ConductorDescent.Interval.StrictTotals

/-!
# When the companion is confined

Collapse both ordinary blocks of a mixed row and all four
pentagons. At most five projected labels remain. For the
negative row, counting products in the long subgroup instead
rules out two seven-cycles.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

omit [Group G] in
theorem row_cover (row : IsRow m B) : Cover m 1 0 (rowBag B) := by
  apply cover_image
  apply card_le_one.mpr
  intro z hz w hw
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hw)
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hy
  exact (row i).trans (row j).symm

theorem flat_products (hk : m ≠ 0) (row : IsRow m B) (t : G) :
    powerCount m 1 (products t B) = Fintype.card G := by
  have all (x) : (B x * star (B (x * t))) ^ m = 1 := by
    rw [product_eq hk row]
    rw [show B x ^ m = 1 from row _, show B _ ^ m = 1 from row _, div_one]
  rw [product_sites, filter_true_of_mem (fun x _ => all x), card_univ]

theorem small_outside (h : Pair k A B) (P : Division k q s A) (d : q ∣ m) (e : s ∣ m)
    (row : IsRow m B) (pack : Packing k (rowBag (correctedList A B t)) L)
    (mem : p ∈ L) : p ∣ m ∨ p ≤ 5 :=
  ((P.form.cover d e).corrected (row_cover row) h.hk h.row h.swap.row t).limit h.hk pack mem

theorem positive_thirteen (h : Pair k A B) (P : Division k 5 13 A)
    (row : IsRow 65 B) (pack : Packing k (rowBag (correctedList A B t)) L) : False := by
  have allowed (p) (hp : p ∈ L) : p = 5 ∨ p = 13 ∨ p = 13 := by
    obtain ⟨pp,pd,_⟩ := pack.part hp
    rcases small_outside h P (by decide) (by decide) row pack hp with d | low
    · rcases pp.dvd_mul.mp (show p ∣ 5 * 13 from d) with a | b
      · exact .inl ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp a)
      exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp b))
    exact .inl (le_antisymm low (h.least.trans_le (Nat.minFac_le_of_dvd pp.two_le pd)))
  obtain ⟨i,j,a,sum,len,_,pos,_⟩ := totals allowed
  have := pos (P.long_mem h pack)
  have := (h.forty pack).sum
  omega

theorem negative_thirteen (h : Pair k A B) (P : Division k 7 13 A)
    (row : IsRow 65 B) (pack : Packing k (rowBag (correctedList A B t)) L)
    (many : 2 ≤ L.count 13) : False := by
  have forty := h.forty pack
  have := forty.two_thirteens many
  have := forty.sum
  have := P.cross pack
  have := (P.required (by decide : 13 ∣ 65) t).1 rfl
  have cost := expense h.hk pack (by decide : ¬ 7 ∣ 65) 1
  rw [corrected_count, flat_products (by decide) row, h.size] at cost
  omega

end ConductorDescent.Interval.Nineteen
