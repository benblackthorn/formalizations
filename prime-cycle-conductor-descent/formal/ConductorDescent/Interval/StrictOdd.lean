module

public import ConductorDescent.Interval.StrictConclusion
import ConductorDescent.Interval.StrictEqual
import ConductorDescent.Interval.StrictRatios

/-!
# Odd orders from fifteen to twenty-five with least prime seven

The two equal-length blocks in each completed row give at most five
powered ratio labels across both rows. No outside prime cycle can use
so few. Each nonidentity corrected lag therefore has the same prime length
for all its cycles.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k q : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

private theorem finish (ko : Odd k) (least : 7 = k.minFac) (hi : Fintype.card G ≤ 25)
    (pair : (A, B) ∈ legendrePairs k G) (l : Double k q q A) (r : Double k q q B)
    (size : q + q = Fintype.card G + 1) : Ready k A B := by
  obtain ⟨na, left⟩ := l.minus size
  obtain ⟨nb, right⟩ := r.minus size
  have qp := l.left
  refine ⟨na, nb, q, 2, qp, left.1, by decide, split_two ko.pos.ne' qp size left,
    split_two ko.pos.ne' qp size right, fun t ne => ?_⟩
  obtain ⟨L, pack, _⟩ := lag_packing ko least (by omega) pair ne
  have D := completed_cover (left.labels qp qp (dvd_refl _) (dvd_refl _))
  have E := completed_cover (right.labels qp qp (dvd_refl _) (dvd_refl _))
  have cov := D.corrected E ko.pos.ne' pair.1 pair.2.1 t
  refine pack.realize ko.pos.ne' qp (fun x mem => ?_) (by
    rw [Fintype.card_sum, Fintype.card_option]; omega)
  obtain ⟨xp, xd, _⟩ := pack.part mem
  have := Nat.minFac_le_of_dvd xp.two_le xd
  exact (Nat.prime_dvd_prime_iff_eq xp qp).mp ((cov.limit ko.pos.ne' pack mem).resolve_right
    (by omega))

theorem odd (ko : Odd k) (least : 7 = k.minFac)
    (lo : 14 ≤ Fintype.card G) (hi : Fintype.card G ≤ 26) (odd : Odd (Fintype.card G))
    (ft : FeitThompson G) (some : (legendrePairs k G).Nonempty) : Assembly.Result k 7 G := by
  refine conclude ko least hi ft ?_ some
  intro A B pair sa sb
  obtain ⟨q, r, l⟩ := double ko least lo hi odd pair.1 sa
  obtain ⟨a, b, s⟩ := double ko least lo hi odd pair.2.1 sb
  have top : Fintype.card G ≤ 25 := by obtain ⟨i, eq⟩ := odd; omega
  obtain ⟨rfl, rfl, rfl, len⟩ := regular ko least top pair l s
  exact finish ko least top pair l s len

end ConductorDescent.Interval.Strict
