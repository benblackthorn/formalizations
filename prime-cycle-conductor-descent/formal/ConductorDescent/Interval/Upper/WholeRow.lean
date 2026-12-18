module

public import ConductorDescent.Interval.Upper.UniqueThirteen

/-!
# The three complete cycles before adding or deleting one copy of one
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

namespace Triple

variable (w : Triple k A)

/-- The three complete cycles. -/
@[expose]
noncomputable def whole :=
  cycleBag w.q w.a + (cycleBag w.r w.c + cycleBag w.s w.d)

theorem full_size : w.whole.card + 1 = Fintype.card G + 2 * w.e := by
  simp only [whole, Multiset.card_add, card_cycleBag]
  rw [← add_assoc w.q, w.length]

theorem minus (h : w.e = 1) : w.whole = {1} + rowBag A := by
  rcases w.layout with ⟨_, _, a, c⟩ | ⟨e, _⟩
  · rw [whole, a, c, add_assoc]
  omega

theorem plus (h : w.e = 0) : rowBag A = {1} + w.whole := by
  rcases w.layout with ⟨e, _⟩ | ⟨_, _, a, c⟩
  · omega
  rw [whole, c, a]

theorem sum_whole :
    w.whole = ∑ i : Fin 3, cycleBag (w.width i) (w.phase i) := by
  rw [Fin.sum_univ_three, add_assoc]
  rfl

/-- The excised or added mark is the only difference from the full blocks. -/
theorem adjust (q : ℕ) (z : ℂ) :
    powerCount q z (rowBag A) + w.e * (if 1 = z then 1 else 0) =
      powerCount q z w.whole + (1 - w.e) * (if 1 = z then 1 else 0) := by
  have one : powerCount q z {1} = if 1 = z then 1 else 0 := by
    rw [powerCount, Multiset.map_singleton, one_pow, Multiset.count_singleton]
    exact if_congr eq_comm rfl rfl
  rcases w.mark with pos | neg
  · rw [w.plus pos, powerCount_add, one, pos]
    omega
  rw [w.minus neg, powerCount_add, one, neg]
  omega

/-- The labels of the q-blocks, with repetitions. -/
@[expose]
noncomputable def codes (q : ℕ) :=
  (w.indices q).val.map (fun i => w.phase i ^ q)

theorem codes_size (q : ℕ) : (w.codes q).card = (w.indices q).card := by
  rw [codes, Multiset.card_map, card_val]

theorem code_mem {q : ℕ} {z : ℂ} : z ∈ w.codes q ↔ z ∈ w.axis q := by
  simp [codes, axis]

theorem part_letters (two : w.TwoPrimes) (given : ∀ i, w.tag i = 1) :
    AllLetters 143 w.whole := by
  intro z hz
  rw [w.sum_whole] at hz
  obtain ⟨i, _, h⟩ := Multiset.mem_sum.mp hz
  have dv : w.width i ∣ 143 := by rcases two i with e | e <;> rw [e] <;> decide
  obtain ⟨r, hr⟩ := dv
  change z ^ 143 = 1
  rw [hr, pow_mul, cycle_power (w.facts i).1 h, ← pow_mul, ← hr]
  exact given i

theorem all_tags (two : w.TwoPrimes) (inside : IsRow 143 A) (i : Fin 3) : w.tag i = 1 := by
  obtain ⟨u⟩ := locate w
  have low := u.lower i
  have h := two i
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (u.sites i).card by omega)
  exact (u.value two hx).symm.trans (inside x)

end Triple

end ConductorDescent.Interval.Upper
