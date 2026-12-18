module

public import ConductorDescent.Interval.DyadicProject
import ConductorDescent.Interval.DyadicCase000
import ConductorDescent.Interval.DyadicCase001
import ConductorDescent.Interval.DyadicCase011
import ConductorDescent.Interval.DyadicCase012
import ConductorDescent.Interval.DyadicCase013
import ConductorDescent.Interval.DyadicCase016
import ConductorDescent.Interval.DyadicCase111
import ConductorDescent.Interval.DyadicCase112
import ConductorDescent.Interval.DyadicCase113
import ConductorDescent.Interval.DyadicCase114
import ConductorDescent.Interval.DyadicCase115
import ConductorDescent.Interval.DyadicCase116
import ConductorDescent.Interval.DyadicCase123
import ConductorDescent.Interval.DyadicCase124
import ConductorDescent.Interval.DyadicCase125
import ConductorDescent.Interval.DyadicCase126

/-!
# Excluding two positive inventories at order sixteen

The labels at the singletons are both zero. Only the nonzero
differences one, two and three enter after a common rescaling.
-/

public section

namespace ConductorDescent.Interval.Dyadic

open Digits Finset

universe u

private theorem done {p : ℕ × ℕ × ℕ} (h : p ∈ firsts) : Done p := by
  simp only [firsts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked000
  · exact checked001
  · exact checked011
  · exact checked012
  · exact checked013
  · exact checked016
  · exact checked111
  · exact checked112
  · exact checked113
  · exact checked114
  · exact checked115
  · exact checked116
  · exact checked123
  · exact checked124
  · exact checked125
  · exact checked126

variable {G : Type u} [Group G] [Fintype G] {A B : G → Fin 7}

/-- The seventh labels of two positive rows cannot obey the lag congruences
in a group of order sixteen. No commutativity hypothesis on G is used. -/
theorem exclude (n : Fintype.card G = 16) {i j k x y z : Fin 7}
    (a : Inventory A i j k) (b : Inventory B x y z) (rule : Rule A B) : False := by
  obtain ⟨Q,_,_,π,onto,q⟩ := quotient n
  obtain ⟨l,r,c,p⟩ := points q
  have size : population π univ 1 = 4 := by
    have h := card_quotient onto
    rw [n,q] at h
    omega
  obtain ⟨t,ne,rep⟩ := representative i j k
  have first := (a.scale ne).sorted.chart p onto size
  have other := (b.scale ne).sorted.chart p onto size
  obtain ⟨u,v⟩ := sorted (t*x) (t*y) (t*z)
  exact (done rep).exclude first other u v (Fin.isLt _) ((rule.scale ne).tests p onto size)

end ConductorDescent.Interval.Dyadic
