module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.Interval.Small.SeptetHigh
import ConductorDescent.SmallNorm.LagProduct

/-!
# Two or eight entries with the base label
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


variable {a b c d z : ℂ}

theorem uniform_block (hk : 0 < k) (hp : p.Prime) (pm : ¬p ∣ m) (ha : a ∈ roots k)
    (pow : (a ^ m) ^ p = 1) (zp : z ^ p = 1) : powerCount m z (cycleBag p a) = 1 := by
  rw [count_coprime hk ha hp (hp.coprime_iff_not_dvd.mpr pm), zp, pow, ite_eq_left rfl]

theorem base_five (hk : 0 < k) (lay : Layer 5 m A B) (pm : ¬5 ∣ m)
    (pair : (A,B) ∈ legendrePairs k G) (h : Lag k 5 (rowBag (correctedList A B t))) :
    powerCount m 1 (rowBag (correctedList A B t)) = 2 ∨
      powerCount m 1 (rowBag (correctedList A B t)) = 8 := by
  obtain ⟨_, a, _, b, _, c, hc, d, hd, eq⟩ := h
  rw [show 10 - 5 = 5 by decide] at eq
  have bound := lay.powers t
  have prod := two_labels (lag_product hk pair.1 pair.2.1 t) bound eq
  rw [eq] at bound ⊢
  have cp := bound c (by simp [cycle_origin (by decide : Nat.Prime 5)])
  have dp := bound d (by simp [cycle_origin (by decide : Nat.Prime 5)])
  have iff : a ^ m = 1 ↔ b ^ m = 1 :=
    ⟨fun h => by simpa [h] using prod, fun h => by simpa [h] using prod⟩
  simp only [powerCount_add, count_full (by decide : Nat.Prime 3) lay.1, iff,
    uniform_block hk (by decide) pm hc cp (one_pow _),
    uniform_block hk (by decide) pm hd dp (one_pow _)]
  split <;> decide

theorem away_five (hk : 0 < k) (lay : Layer 5 m A B) (pm : ¬5 ∣ m)
    (eight : powerCount m 1 (rowBag (correctedList A B t)) = 8)
    (h : Lag k 5 (rowBag (correctedList A B t))) (nz : z ≠ 1) (zp : z ^ 5 = 1) :
    powerCount m z (rowBag (correctedList A B t)) = 2 := by
  obtain ⟨_, a, _, b, _, c, hc, d, hd, eq⟩ := h
  rw [show 10 - 5 = 5 by decide] at eq
  have bound := lay.powers t
  rw [eq] at bound eight ⊢
  have cp := bound c (by simp [cycle_origin (by decide : Nat.Prime 5)])
  have dp := bound d (by simp [cycle_origin (by decide : Nat.Prime 5)])
  simp only [powerCount_add, count_full (by decide : Nat.Prime 3) lay.1,
    uniform_block hk (by decide) pm hc cp (one_pow _),
    uniform_block hk (by decide) pm hd dp (one_pow _)] at eight
  have both : a ^ m = 1 ∧ b ^ m = 1 := by split_ifs at eight <;> first | omega | tauto
  simp only [powerCount_add, count_full (by decide : Nat.Prime 3) lay.1, both.1, both.2,
    ite_eq_right nz.symm, uniform_block hk (by decide) pm hc cp zp,
    uniform_block hk (by decide) pm hd dp zp]

end ConductorDescent.Interval.Small.Septet
