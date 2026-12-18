module

public import ConductorDescent.SmallNorm.PowerPeriods
import Mathlib.GroupTheory.Sylow

/-!
# A two-colouring cannot always cross in triples

Suppose both colours occur on a group of order ten and each shift
sends zero or three sites out of one colour. Counting the shifts
gives a nontrivial period and
forces an even colour size. Every involution must now preserve the
colour. The same holds for all its conjugates, so the crossing sets
themselves have even size.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Finset

universe u

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]
  {S : Finset G} {t : G}

/-- Sites leaving S under right multiplication by t. -/
@[expose]
def leaving (S : Finset G) (t : G) : Finset G := S.filter fun x => x * t ∉ S

omit [Fintype G] in
private theorem closed (none : (leaving S t).card = 0) (x : G) (hx : x ∈ S) :
    x * t ∈ S := by
  by_contra outside
  have hit : x ∈ leaving S t := mem_filter.mpr ⟨hx, outside⟩
  rw [card_eq_zero.mp none] at hit
  exact notMem_empty _ hit

private theorem mass (size : Fintype.card G = 10) (S : Finset G) :
    (∑ t, (leaving S t).card) = S.card * (10 - S.card) := by
  unfold leaving
  simp only [card_filter]
  rw [sum_comm]
  have count (x : G) : (∑ t, if x * t ∉ S then 1 else 0) = 10 - S.card := by
    refine (Equiv.sum_comp (Equiv.mulLeft x) (fun u => if u ∉ S then 1 else 0)).trans ?_
    rw [← card_filter, show univ.filter (fun u => u ∉ S) = Sᶜ by ext; simp, card_compl, size]
  simp only [count, sum_const, smul_eq_mul]

private theorem even_size (size : Fintype.card G = 10) (few : S.card < 10)
    (cuts : ∀ t, (leaving S t).card = 0 ∨ (leaving S t).card = 3) :
    2 ∣ S.card := by
  have total := mass size S
  have dv : 3 ∣ S.card * (10 - S.card) := by
    rw [← total]
    exact dvd_sum (fun t _ => by rcases cuts t with h | h <;> simp [h])
  obtain ⟨g, ne, none⟩ : ∃ g : G, g ≠ 1 ∧ (leaving S g).card = 0 := by
    by_contra! no
    have eq : (∑ t ∈ univ.erase (1 : G), (leaving S t).card) = 27 := by
      rw [sum_congr rfl (g := fun _ => 3) (fun t ht =>
        (cuts t).resolve_left (no t (mem_erase.mp ht).1)), sum_const,
        card_erase_of_mem (mem_univ _), card_univ, size]
      rfl
    have cap : S.card * (10 - S.card) ≤ 25 := by
      have test : ∀ i : Fin 10, i.val * (10 - i.val) ≤ 25 := by decide
      exact test ⟨_, few⟩
    rw [← sum_erase_add _ _ (mem_univ 1), eq] at total
    omega
  have d : orderOf g ∣ 10 := size ▸ orderOf_dvd_card
  have e := stable_card S (closed none)
  have pos := orderOf_pos g
  have gt : orderOf g ≠ 1 := fun h => ne (orderOf_eq_one_iff.mp h)
  have low := Nat.le_of_dvd (by decide : 0 < 10) d
  have test : ∀ i : Fin 10, ∀ j : Fin 11, 1 < j.val → j.val ∣ 10 → j.val ∣ i.val →
      3 ∣ i.val * (10 - i.val) → 2 ∣ i.val := by decide
  exact test ⟨_, few⟩ ⟨orderOf g, by omega⟩ (show 1 < orderOf g by omega) d e dv

theorem no_triple_cuts (size : Fintype.card G = 10) (pos : 0 < S.card) (few : S.card < 10)
    (cuts : ∀ t, (leaving S t).card = 0 ∨ (leaving S t).card = 3) : False := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have even := even_size size few cuts
  have stable (u : G) (two : u * u = 1) (x : G) (hx : x ∈ S) : x * u ∈ S := by
    by_cases eq : u = 1
    · rwa [eq, mul_one]
    have ord := orderOf_eq_prime (p := 2) (by rw [sq, two]) eq
    have filter := stable_card (t := u) (S.filter fun x => x * u ∈ S) (by
      intro y hy
      obtain ⟨inS, hit⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hit, by rw [mul_assoc, two, mul_one]; exact inS⟩)
    rw [ord] at filter
    have count : (S.filter fun x => x * u ∈ S).card + (leaving S u).card = S.card :=
      card_filter_add_card_filter_not _
    have := cuts u
    exact closed (t := u) (by omega) x hx
  obtain ⟨u, ord⟩ := exists_prime_orderOf_dvd_card (G := G) 2 (by rw [size]; decide)
  have two : u * u = 1 := by rw [← sq, ← ord, pow_orderOf_eq_one]
  have zero (t : G) : (leaving S t).card = 0 := by
    have conj : (t⁻¹ * u * t) * (t⁻¹ * u * t) = 1 := by
      simp only [mul_assoc, mul_inv_cancel_left, ← mul_assoc u u, two, one_mul, inv_mul_cancel]
    have bound := stable_card (t := u) (leaving S t) (by
      intro x hx
      obtain ⟨hit, miss⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨stable u two x hit, fun bad => miss ?_⟩
      have h := stable _ conj (x * u * t) bad
      simpa only [mul_assoc, mul_inv_cancel_left, ← mul_assoc u u, two, one_mul] using h)
    rw [ord] at bound
    have := cuts t
    omega
  have total := mass size S
  simp only [zero, sum_const_zero] at total
  exact (Nat.mul_pos pos (Nat.sub_pos_of_lt few)).ne total

end ConductorDescent.SmallNorm.Time.Ten
