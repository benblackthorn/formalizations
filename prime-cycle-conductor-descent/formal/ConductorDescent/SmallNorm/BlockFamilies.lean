module

public import ConductorDescent.SmallNorm.IndexedBlocks
public import ConductorDescent.SmallNorm.RatioDirections
public import ConductorDescent.SmallNorm.SevenRows
public import ConductorDescent.SmallNorm.PuncturedCycles

/-!
# The two kinds of block families

Literal companions use a subset of a seven-cycle and two full blocks.
In the other case three punctured pentagons have multipliers among
the seventh roots. These three give the same thirty-fifth power.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A : G → ℂ}
  {a b c : ℂ} {X : Multiset ℂ} {S : Finset (Fin 7)}

theorem seventh_block (S : Finset (Fin 7)) : PartialBlock 7 1 (seventhBag S) := by
  constructor
  · exact Multiset.Nodup.map (fun i j h => Fin.ext ((root_primitive 7
      (by decide)).pow_inj i.isLt j.isLt h)) S.nodup
  exact fun x hx => (seventh_letters (dvd_refl 7) S x hx : x ^ 7 = 1).trans (one_pow _).symm

theorem triangle_blocks (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (pd : p ∣ m) (qd : q ∣ m) (rd : r ∣ m) (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (block : PartialBlock p a X)
    (eq : rowBag A = X + (cycleBag q b + cycleBag r c)) :
    Nonempty (IndexedBlocks m A ![p, q, r] ![a, b, c]) := by
  refine index_blocks ?_ ?_ ?_ ![X, cycleBag q b, cycleBag r c] ?_ ?_
  · intro i
    fin_cases i
    exacts [pp, qp, rp]
  · intro i
    fin_cases i
    exacts [pd, qd, rd]
  · intro i
    fin_cases i
    exacts [na, nb, nc]
  · intro i
    fin_cases i
    exacts [block, full_block qp nb, full_block rp nc]
  simpa [Fin.sum_univ_succ] using eq

theorem punctured_block (nz : a ≠ 0) : PartialBlock 5 a (puncture 5 a) := by
  have fp : Nat.Prime 5 := by decide
  exact ⟨(full_block fp nz).1.erase _, fun _ hx =>
    cycle_power fp (Multiset.mem_of_le (Multiset.erase_le _ _) hx)⟩

private theorem at_most_three {h d : ℂ} (good : NontrivialRatio h)
    (x : a ^ 35 = 1) (y : b ^ 35 = 1) (z : c ^ 35 = 1) (nd : d ≠ 0) :
    (directions 35 ![a, b, c, d] h).card ≤ 3 := by
  have same : d ^ 35 / d ^ 35 ≠ h := by
    rw [div_self (pow_ne_zero _ nd)]
    exact good.ne.symm
  rw [directions, card_filter, sum_product]
  simp only [Fin.sum_univ_four]
  by_cases e : d ^ 35 = h
  · simp [x, y, z, e, good.diff, good.ne.symm,
      div_self good.nz]
  simp [same, x, y, z, e, good.ne.symm]
  split <;> decide

/-- A punctured row has at most three possible directions at nonbase
ratios. The last block may be a pentagon or a seven-cycle. -/
theorem punctured_blocks (qp : q.Prime) (dv : q ∣ 35) (nz : b ≠ 0)
    (three : S.card = 3) (eq : rowBag A = punctures 5 (seventhBag S) + cycleBag q b) :
    ∃ f : Fin 4 → ℂ, Nonempty (IndexedBlocks 35 A ![5, 5, 5, q] f) ∧
      (∀ h, NontrivialRatio h → (directions 35 f h).card ≤ 3) ∧
      (∀ i, i ≠ 3 → f i ^ 35 = 1) ∧ f 3 = b := by
  obtain ⟨x, y, z, form⟩ := Multiset.card_eq_three.mp ((seventh_card S).trans three)
  have low := seventh_letters (dvd_refl 7) S
  have high := seventh_letters (by decide : 7 ∣ 35) S
  rw [form] at low high eq
  have hx : x ∈ ({x, y, z} : Multiset ℂ) := by simp
  have hy : y ∈ ({x, y, z} : Multiset ℂ) := by simp
  have hz : z ∈ ({x, y, z} : Multiset ℂ) := by simp
  have nx := letter_ne_zero (by decide : 7 ≠ 0) (low _ hx)
  have ny := letter_ne_zero (by decide : 7 ≠ 0) (low _ hy)
  have nz' := letter_ne_zero (by decide : 7 ≠ 0) (low _ hz)
  refine ⟨![x, y, z, b], ?_, fun _ h =>
    at_most_three h (high _ hx) (high _ hy) (high _ hz) nz, ?_, rfl⟩
  · refine index_blocks ?_ ?_ ?_ ![puncture 5 x, puncture 5 y, puncture 5 z, cycleBag q b] ?_ ?_
    · intro i
      fin_cases i <;> first | exact qp | exact (by decide : Nat.Prime 5)
    · intro i
      fin_cases i <;> first | exact dv | exact (by decide : 5 ∣ 35)
    · intro i
      fin_cases i
      exacts [nx, ny, nz', nz]
    · intro i
      fin_cases i
      exacts [punctured_block nx, punctured_block ny, punctured_block nz', full_block qp nz]
    simpa [punctures, Fin.sum_univ_succ, add_assoc] using eq
  intro i ne
  fin_cases i
  exacts [high _ hx, high _ hy, high _ hz, (ne rfl).elim]

end ConductorDescent.SmallNorm
