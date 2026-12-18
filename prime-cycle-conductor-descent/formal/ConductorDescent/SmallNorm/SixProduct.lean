module

public import ConductorDescent.SmallNorm.SixLags
import ConductorDescent.Interval.LagCounts
import ConductorDescent.SmallNorm.LagProduct
import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.SmallNorm.PowerPartition
import ConductorDescent.SmallNorm.Projection
import ConductorDescent.SmallNorm.TwoColors
import ConductorDescent.Interval.PowerImages
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Applications.ProjectedEnergy

/-!
# The fifth powers at each lag

The companion supplies six base entries modulo the fifteenth
roots, in addition to the two corrections. The other row has
at most two such labels. Evenness puts the pentagon and at least
one triangle at the base. Reality pairs the remaining two triangle
labels. The product then fixes the fifth power of the pentagon.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k : ℕ} {X : Multiset ℂ} {a b c d : ℂ}

private theorem positions (many : 8 ≤ powerCount 15 1 X) (even : powerCount 15 1 X % 2 = 0)
    (form : X = cycleBag 3 a + (cycleBag 3 b + (cycleBag 3 c + cycleBag 5 d))) :
    d ^ 15 = 1 ∧ (a ^ 15 = 1 ∨ b ^ 15 = 1 ∨ c ^ 15 = 1) := by
  simp only [form, powerCount_add, count_full (by decide : Nat.Prime 3) (by decide : 3 ∣ 15),
    count_full (by decide : Nat.Prime 5) (by decide : 5 ∣ 15)] at many even
  split_ifs at many even <;> first | omega | simp [*]

private theorem pentagon (ho : Odd k) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (hc : c ∈ roots k) (many : 8 ≤ powerCount 15 1 X) (even : powerCount 15 1 X % 2 = 0)
    (real : star (X.map (· ^ 15)).sum = (X.map (· ^ 15)).sum) (prod : X.prod = 1)
    (form : X = cycleBag 3 a + (cycleBag 3 b + (cycleBag 3 c + cycleBag 5 d))) :
    d ^ 5 = 1 := by
  obtain ⟨base, some⟩ := positions many even form
  have eq : star (a ^ 15 + b ^ 15 + c ^ 15) = a ^ 15 + b ^ 15 + c ^ 15 := by
    simp only [form, Multiset.map_add, Multiset.sum_add,
      cycle_repeat (by decide : Nat.Prime 3) (by decide : 3 ∣ 15),
      cycle_repeat (by decide : Nat.Prime 5) (by decide : 5 ∣ 15),
      Multiset.sum_replicate, nsmul_eq_mul, base] at real
    push_cast at real
    simp only [star_add, star_mul', star_one, star_ofNat] at real ⊢
    linear_combination real / 3
  have trio := real_triple ho (letter_pow ha) (letter_pow hb) (letter_pow hc) some eq
  have power := congrArg (· ^ 5) prod
  simp only [form, Multiset.prod_add, odd_cycle_product (by decide : Odd 3),
    odd_cycle_product (by decide : Odd 5), mul_pow, one_pow] at power
  rw [← pow_mul, ← pow_mul b, ← pow_mul c, ← mul_assoc, ← mul_assoc, trio, one_mul] at power
  exact coprime_roots (by decide : Nat.Coprime 3 5) (by rw [← pow_mul]; exact base) power

private theorem fifth_sum (ho : Odd k) (least : 3 = k.minFac) (cyc : Cycles k X)
    (size : X.card = 14) (many : 8 ≤ powerCount 15 1 X) (even : powerCount 15 1 X % 2 = 0)
    (real : star (X.map (· ^ 15)).sum = (X.map (· ^ 15)).sum) (prod : X.prod = 1) :
    (X.map (· ^ 5)).sum = 5 := by
  rcases fourteen_lengths ho least cyc size with
    ⟨_, _, a, ha, b, hb, form⟩ | ⟨_, _, a, _, b, hb, form⟩ |
    ⟨td, a, ha, _, ⟨_, b, hb, _, ⟨_, _, c, hc, d, _, rfl⟩, rfl⟩, form⟩
  · rw [form, powerCount_add,
      count_coprime ho.pos ha (by decide : Nat.Prime 7) (by decide),
      count_coprime ho.pos hb (by decide : Nat.Prime 7) (by decide)] at many
    split_ifs at many <;> omega
  · rw [form, powerCount_add, count_full (by decide : Nat.Prime 3) (by decide),
      count_coprime ho.pos hb (by decide : Nat.Prime 11) (by decide)] at many
    split_ifs at many <;> omega
  have base := pentagon ho ha hb hc many even real prod form
  simp only [form, Multiset.map_add, Multiset.sum_add, off_block (by decide) td ha
    (by decide : Nat.Coprime 5 3), off_block (by decide) td hb (by decide : Nat.Coprime 5 3),
    off_block (by decide) td hc (by decide : Nat.Coprime 5 3),
    collapse (by decide : Nat.Prime 5), base]
  norm_num

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

theorem six_product (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 6)
    (pair : (A, B) ∈ legendrePairs k G) (first : Two k 3 3 (rowBag A))
    (second : IsRow 15 B) (t : G) (ne : t ≠ 1) :
    ((rowBag (correctedList A B t)).map (· ^ 5)).sum = 5 := by
  obtain ⟨_, _, a, _, b, _, form⟩ := first
  have colors (x : G) : A x ^ 15 = a ^ 15 ∨ A x ^ 15 = b ^ 15 := by
    have mem : A x ∈ rowBag A := Multiset.mem_map_of_mem A (mem_univ_val _)
    rw [form] at mem
    rw [show 15 = 3 * 5 by decide, pow_mul, pow_mul, pow_mul]
    exact (Multiset.mem_add.mp mem).imp
      (fun h => congrArg (· ^ 5) (cycle_power (by decide) h))
      (fun h => congrArg (· ^ 5) (cycle_power (by decide) h))
  have parity := two_labels ho.pos (A := A) pair.1 colors t
  have all : powerCount 15 1 (products t B) = 6 := by
    have count : powerCount 15 1 (rowBag B) = Fintype.card G := by
      simp [powerCount_row, show ∀ x, B x ^ 15 = 1 from second]
    have low := overlap_bound ho.pos.ne' (A := B) pair.2.1 15 1 t
    have high := powerCount_le 15 1 (products t B)
    rw [products, card_rowBag] at high
    rw [← products] at high
    omega
  apply fifth_sum ho least (six_lags ho least size pair t ne)
    (by rw [corrected_length, size]) _ _ _ (lag_product ho.pos pair.1 pair.2.1 t)
  · rw [corrected_count, all]
    omega
  · rw [corrected_count, all]
    omega
  have real := two_colors_real (A := fun x => A x ^ 15) colors t
  have real' := two_colors_real (A := fun x => B x ^ 15) (a := 1) (b := 1)
    (fun x => .inl (second x)) t
  rw [powered_lag, star_add, star_add, real, real', star_ofNat]

end ConductorDescent.SmallNorm
