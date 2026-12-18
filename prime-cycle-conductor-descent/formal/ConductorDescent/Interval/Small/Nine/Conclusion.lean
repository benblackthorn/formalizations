module

import ConductorDescent.Interval.Small.Nine.Ends
public import ConductorDescent.Interval.Small.Descent
import ConductorDescent.Interval.PowerImages
import ConductorDescent.Interval.PrimeComparison
import ConductorDescent.SmallNorm.Nine

/-!
# Conductor descent on both groups of order nine
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


omit [Group G] in
private theorem negative (size : Fintype.card G = 9) (fifth : IsRow 5 A)
    (sign : rowSum A = -1 ∨ rowSum A = 1) : rowSum A = -1 := by
  refine sign.resolve_right fun eq => ?_
  have single : IsRow 5 (fun _ : Unit => (1 : ℂ)) := fun _ => one_pow _
  have same : rowSum A = rowSum (fun _ : Unit => (1 : ℂ)) := by rw [eq]; simp [rowSum]
  have counts := compare_occurrences (by decide) fifth single same (one_pow _)
  rw [size, Fintype.card_unit] at counts
  omega

omit [Group G] in
private theorem divisor (size : Fintype.card G = 9) (legal : IsRow k A)
    (fifth : IsRow 5 A) (minus : rowSum A = -1) : 5 ∣ k := by
  by_contra bad
  have cop := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr bad
  have all : A = fun _ => 1 := funext fun x => coprime_roots cop (fifth x) (legal x)
  rw [all, rowSum, sum_const, card_univ, size] at minus
  norm_num at minus

theorem at_nine (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 9) :
    (legendrePairs k G).Nonempty → Assembly.Result k 3 G := by
  refine descent ho least (by omega) (nonzero_through_nine ho least size.le) ?_
  intro A B pair sa sb
  obtain ⟨a,b⟩ := fifth_rows ho least size pair sa sb
  have minus := negative size a sa
  exact ⟨5,2,by decide,divisor size pair.1 a minus,by omega,
    ⟨a,b,pair.2.2⟩,minus,negative size b sb⟩

end ConductorDescent.Interval.Small.NineSites
