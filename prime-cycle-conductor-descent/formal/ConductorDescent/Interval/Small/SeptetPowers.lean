module

public import ConductorDescent.Interval.Small.SeptetLags
import ConductorDescent.SmallNorm.Projection
import ConductorDescent.SmallNorm.SixSevenths
import ConductorDescent.Interval.AssemblyBags

/-!
# Detecting the heptagons by seventh powers
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

theorem Row.seventh (n : Fintype.card G = 7) (h : Row k A) :
    let z := ((rowBag A).map (· ^ 7)).sum
    z * star z = 1 := by
  dsimp only
  rcases h with pos | neg
  · obtain ⟨X, adj, parts⟩ := pos.form
    have hz := parts.triangles (by decide : Nat.Coprime 7 3)
    have eq := (adj.plus (by rw [two_size parts, n])).2
    rw [eq, Multiset.map_add, Multiset.sum_add, hz]
    simp
  obtain ⟨a3, a5, a, ha, b, hb, eq⟩ := (neg.minus (by omega)).2
  rw [Assembly.completed] at eq
  have out := congrArg (fun V : Multiset ℂ => (V.map (· ^ 7)).sum) eq
  simp only [Multiset.map_cons, Multiset.sum_cons, one_pow, Multiset.map_add, Multiset.sum_add,
    off_block (by decide) a3 ha (by decide : Nat.Coprime 7 3),
    off_block (by decide) a5 hb (by decide : Nat.Coprime 7 5), zero_add] at out
  have z : ((rowBag A).map (· ^ 7)).sum = -1 := by linear_combination out
  rw [z]
  simp

theorem Lag.no_seventh (dv : 3 ∣ k) (h : Lag k 5 X) : (X.map (· ^ 7)).sum = 0 := by
  obtain ⟨d5, a, ha, b, hb, c, hc, d, hd, rfl⟩ := h
  simp only [show 10 - 5 = 5 by decide, Multiset.map_add, Multiset.sum_add,
    off_block (by decide) dv ha (by decide : Nat.Coprime 7 3),
    off_block (by decide) dv hb (by decide : Nat.Coprime 7 3),
    off_block (by decide) d5 hc (by decide : Nat.Coprime 7 5),
    off_block (by decide) d5 hd (by decide : Nat.Coprime 7 5), zero_add]

theorem Lag.seventh (dv : 3 ∣ k) (h : Lag k 7 X) :
    (X.map (· ^ 7)).sum / ((7 : ℕ) : ℂ) - ((0 : ℕ) : ℂ) ∈ roots k := by
  obtain ⟨_, a, ha, b, hb, c, hc, d, hd, rfl⟩ := h
  simp only [show 10 - 7 = 3 by decide, Multiset.map_add, Multiset.sum_add,
    off_block (by decide) dv ha (by decide : Nat.Coprime 7 3),
    off_block (by decide) dv hb (by decide : Nat.Coprime 7 3),
    off_block (by decide) dv hc (by decide : Nat.Coprime 7 3),
    SmallNorm.collapse (by decide : Nat.Prime 7), zero_add, Nat.cast_zero, sub_zero]
  rw [mul_div_cancel_left₀ _ (by norm_num : ((7 : ℕ) : ℂ) ≠ 0)]
  exact letter_pow hd

end ConductorDescent.Interval.Small.Septet
