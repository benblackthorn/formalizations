module

public import ConductorDescent.SmallNorm.SingleTen
import ConductorDescent.SmallNorm.LagProduct
import ConductorDescent.Interval.PowerImages
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# A single row of fifteenth roots

The product of each corrected lag is one. The two triangles
therefore force the pentagon to lie in the fifth roots.
Consequently there must be exactly six agreements of fifth
powers at every nonidentity lag. This would give 64 agreeing
ordered pairs of sites, impossible for a set of size ten.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary Finset ConductorDescent.Interval

universe u

variable {G : Type u} [Fintype G] {k : ℕ} {B : G → ℂ}

private theorem agreement_gap (size : Fintype.card G = 10) (m : ℕ) (B : G → ℂ) :
    agreements m (rowBag B) ≠ 64 := by
  intro eq
  let count := fun a => powerCount m a (rowBag B)
  have total : ∑ x, count (B x ^ m) = 64 := by
    rw [agreements, rowBag, Multiset.map_map] at eq
    exact eq
  obtain ⟨a, large⟩ : ∃ a, 7 ≤ count a := by
    by_contra! small
    have bound := sum_le_sum (s := univ) (f := fun x => count (B x ^ m))
      (g := fun _ => 6) (fun x _ => Nat.le_of_lt_succ (small _))
    rw [sum_const, card_univ, total, size] at bound
    exact (by decide : ¬64 ≤ 10 • (6 : ℕ)) bound
  have lower : 10 + count a * (count a - 1) ≤ 64 := by
    rw [← size, ← eq]
    exact agreements_one_label _ _ _
  have seven : count a = 7 := by
    by_contra bad
    have := Nat.mul_le_mul (show 8 ≤ count a by omega) (show 7 ≤ count a - 1 by omega)
    omega
  have point (x : G) : count (B x ^ m) ≤ (3 + (if B x ^ m = a then 1 else 0) * 4) := by
    by_cases same : B x ^ m = a
    · rw [same, seven, ite_eq_left rfl]
    have bound : count (B x ^ m) + count a ≤ 10 := by
      unfold count
      rw [powerCount_row, powerCount_row, ← sum_add_distrib, ← size]
      rw [show Fintype.card G = ∑ _ : G, (1 : ℕ) by simp]
      exact sum_le_sum (s := univ) (f := fun y =>
        (if B y ^ m = B x ^ m then 1 else 0) + (if B y ^ m = a then 1 else 0))
        (g := fun _ => 1) (fun y _ => by split_ifs <;> first | decide | grind)
    omega
  have bound := sum_le_sum (s := univ) (fun x _ => point x)
  rw [total, sum_add_distrib, sum_const, card_univ, size, smul_eq_mul, ← sum_mul,
    ← powerCount_row] at bound
  unfold count at seven
  omega

variable [Group G]

private theorem base_count (single : LoneRow k B) (base : IsRow 15 B) {t : G} (ne : t ≠ 1) :
    powerCount 5 1 (products t B) = 6 := by
  let R := 1 ::ₘ products t B
  have legal : AllLetters 15 R := by
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hit
    · exact one_pow _
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hit
    exact letter_product_star (base x) (base (x * t))
  have prod : R.prod = 1 := by
    unfold R
    rw [Multiset.prod_cons, one_mul]
    exact row_product single.odd.pos single.row t
  obtain ⟨_, a, ha, _, ⟨_, _, b, hb, c, hc, rfl⟩, form⟩ := single.split ne
  have eq : R = cycleBag 3 a + (cycleBag 3 b + cycleBag 5 c) := form
  have center {u : ℂ} {p : ℕ} (pp : p.Prime) (hu : u ∈ roots k) :
      u ∈ cycleBag p u := cycle_mem pp (letter_ne_zero single.odd.pos.ne' hu) rfl
  have left : a ^ 15 = 1 := legal a (by
    rw [eq]; exact Multiset.mem_add.mpr (.inl (center (by decide) ha)))
  have middle : b ^ 15 = 1 := legal b (by
    rw [eq]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl (center (by decide) hb)))))
  have right : c ^ 15 = 1 := legal c (by
    rw [eq]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inr (center (by decide) hc)))))
  have fifth : c ^ 5 = 1 := by
    apply coprime_roots (by decide : Nat.Coprime 5 3) _ (by rw [← pow_mul]; exact right)
    have p := congrArg (· ^ 5) prod
    rw [eq, Multiset.prod_add, Multiset.prod_add, odd_cycle_product (by decide),
      odd_cycle_product (by decide), odd_cycle_product (by decide), mul_pow, mul_pow,
      ← pow_mul a, ← pow_mul b, show 3 * 5 = 15 by rfl, left, middle, one_mul, one_mul,
      one_pow] at p
    exact p
  have count : powerCount 5 1 R = 7 := by
    rw [eq, powerCount_add, powerCount_add, count_full (by decide) dvd_rfl, fifth,
      count_coprime single.odd.pos ha (by decide) (by decide),
      count_coprime single.odd.pos hb (by decide) (by decide), ← pow_mul a, ← pow_mul b,
      show 5 * 3 = 15 by rfl, left, middle, one_pow]
    simp
  simp only [R, powerCount, Multiset.map_cons, one_pow, Multiset.count_cons_self] at count
  exact Nat.succ.inj count

theorem LoneRow.outside (single : LoneRow k B) : ¬IsRow 15 B := by
  classical
  intro base
  apply agreement_gap single.size 5 B
  rw [← agreement_total single.odd.pos single.row, ← sum_erase_add _ _ (mem_univ 1),
    sum_congr rfl (g := fun _ => 6) (fun t ht => base_count single base (mem_erase.mp ht).1),
    sum_const, card_erase_of_mem (mem_univ _), power_matches single.odd.pos single.row]
  simp [single.size]

end ConductorDescent.SmallNorm.Time.Ten
