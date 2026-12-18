module

public import ConductorDescent.Interval.SignedThreshold

/-!
# A nontrivial mixed difference forces an outside cycle

A selected rectangle is wider than the singleton allowance. Thus some
cycle meeting it must pay less than the required amount. This cannot
be a short cycle. At a label without a fifth line, the resulting
outside cycle uses at most one value missing from the two triangles.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {X Y : Finset G} {t : G} {z v : ℂ}

theorem Tile.step_axis (tile : Tile k A B t r z) (L : Layout k A) (R : Layout k B)
    (hk : 0 < k) (least : 5 = k.minFac) (big : 11 ≤ r)
    (mem : v ∈ cycleBag r z) (ne : v ^ 35 ≠ 1) : v ^ 35 ∈ axis r := by
  refine (axis_mem tile.prime).mpr ⟨ne,?_⟩
  rw [pow_right_comm,cycle_power tile.prime mem,pow_right_comm,tile.base L R hk least big]

theorem Panel.fails (P : Panel L) (hk : 0 < k) (least : 5 = k.minFac)
    (good : NontrivialRatio P.step) (tile : Tile k A B t r z)
    (short : r = 5 ∨ r = 7) (off : z ^ r ∉ lines L R 35 r (z ^ 35))
    (step : z ^ 35 = P.step ∨ z ^ 35 = P.step⁻¹) :
    (if (lines L R 35 5 P.step).card = 0 then 1 else 2) * (if r ∣ 35 then 1 else 2) ≤
      cost L R t (cycleBag r z) := by
  have dv : r ∣ 35 := by rcases short with rfl | rfl <;> decide
  have ne : z ^ 35 ≠ 1 := by
    rcases step with h | h
    · exact h.trans_ne good.ne
    exact h.trans_ne (inv_ne_one.mpr good.ne)
  have ok := nontrivial_ratio hk least (letter_pow tile.letter) ne
  have charge := tile.deficit hk (dvd_refl 35) dv ok off
  rw [ite_eq_left dv,mul_one]
  rcases step with e | e
  · rw [e] at charge
    rcases short with rfl | rfl <;> split <;> omega
  rw [e,line_reverse] at charge
  rcases short with rfl | rfl <;> split <;> omega

theorem Panel.force (P : Panel L) (R : Layout k B) (hk : 0 < k) (least : 5 = k.minFac)
    (tiles : Tiled k A B) (ne : P.step ≠ 1) :
    ∃ t, t ≠ 1 ∧ ∃ r z, Tile k A B t r z ∧ 11 ≤ r ∧ P.step ∈ axis r ∧
      cost L R t (cycleBag r z) <
        (if (lines L R 35 5 P.step).card = 0 then 1 else 2) * 2 := by
  have good := P.good hk least ne
  obtain ⟨X,Y,xs,ys,x,y,avoid⟩ :=
    P.trim hk (lines L R 35 5 P.step) (lines L R 35 7 P.step)
  by_contra! failed
  apply (P.excess R hk good x y).not_ge
  apply P.budget hk good tiles xs ys
  intro t nt r z tile v mem hit
  rcases show 11 ≤ r ∨ (r = 5 ∨ r = 7) by have := tile.high least; omega with big | short
  · have axisStep : P.step ∈ axis r := by
      rcases mem_union.mp hit with f | b
      · have e := P.forward hk xs ys f
        exact e ▸ tile.step_axis L R hk least big mem (e.trans_ne ne)
      have e := P.reverse hk xs ys b
      have a := tile.step_axis L R hk least big mem (e.trans_ne (inv_ne_one.mpr ne))
      rw [e] at a
      simpa using axis_inv tile.prime a
    have no : ¬r ∣ 35 := tile.prime.coprime_iff_not_dvd.mp (large_free tile.prime big)
    rw [ite_eq_right no]
    exact failed t nt r z tile big axisStep
  have dv : r ∣ 35 := by rcases short with rfl | rfl <;> decide
  have eq := cycle_label tile.prime dv mem
  have first : ∀ x ∈ X, ∀ y ∈ Y, (A x * star (A y)) ^ r ∉ lines L R 35 r P.step := by
    intro a ha b hb
    rcases short with rfl | rfl
    · exact (avoid a ha b hb).1
    exact (avoid a ha b hb).2
  rcases mem_union.mp hit with f | b
  · have e := eq.symm.trans (P.forward hk xs ys f)
    apply P.fails hk least good tile short _ (.inl e)
    rw [e,← cycle_power tile.prime mem]
    obtain ⟨a,ha,hb,rfl⟩ := mem_cells.mp f
    exact first a ha _ hb
  have e := eq.symm.trans (P.reverse hk xs ys b)
  apply P.fails hk least good tile short _ (.inr e)
  rw [e,← cycle_power tile.prime mem]
  obtain ⟨a,ha,hb,rfl⟩ := mem_cells.mp b
  intro h
  have rev := line_inv h
  rw [inv_inv,← inv_pow,inverse_product hk L.row] at rev
  exact first _ hb a ha rev

end ConductorDescent.Interval.SignedEven
