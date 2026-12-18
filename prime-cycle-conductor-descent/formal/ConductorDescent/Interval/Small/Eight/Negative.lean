module

public import ConductorDescent.Interval.Small.Eight.Bags

/-!
# Locating the negative lists
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}

variable {ξ x y : ℂ} {i j n : ℕ}


/-- Two rotated triangles together with the two nonidentity cube roots of unity. -/
@[expose]
noncomputable def triple (a b : ℂ) : Multiset ℂ :=
  root 3 ::ₘ root 3 ^ 2 ::ₘ (cycleBag 3 a + cycleBag 3 b)

theorem triple_swap (a b : ℂ) : triple a b = triple b a := by
  rw [triple, triple, add_comm]

private theorem ordered (h : IsPrimitiveRoot ξ 105) (e : ξ ^ 35 = root 3)
    (hi : i < 35) (hj : j < 35) (short : (j+35-i)%35 < 18) :
    ∃ n ≤ 700, Fits ξ (triple (ξ ^ i) (ξ ^ j)) n := by
  let n := (j+35-i)%35*35+i
  have hn : n < 630 := by unfold n; omega
  have x : n % 35 = i := by unfold n; omega
  have y : (n%35 + n/35)%35 = j := by unfold n; omega
  refine ⟨n,by omega,_,_,NineSites.unused,?_⟩
  rw [word, ite_eq_left hn, y, x, negative_bag h e (by omega) (by omega),
    NineSites.read_base _ _ _ (by omega : i < 105),
    NineSites.read_base _ _ _ (by omega : j < 105)]
  rfl

private theorem base_full (h : IsPrimitiveRoot ξ 105) (e : ξ ^ 35 = root 3)
    (hi : i < 35) (nb : b ≠ 0) :
    ∃ n ≤ 700, Fits ξ (triple (ξ ^ i) b) n := by
  by_cases base : b ^ 105 = 1
  · obtain ⟨j,hj,hb⟩ := NineSites.inside h (by decide) (by decide : 3 * 35 = 105) nb base
    have eq : triple (ξ ^ i) b = triple (ξ ^ i) (ξ ^ j) := by rw [triple, triple, hb]
    rw [eq]
    by_cases short : (j+35-i)%35 < 18
    · exact ordered h e hi hj short
    rw [triple_swap]
    exact ordered h e hj hi (by omega)
  refine ⟨630+i,by omega,_,_,NineSites.spare nb base,?_⟩
  rw [word, ite_eq_right (by omega : ¬ 630+i < 630), ite_eq_left (by omega : 630+i < 665),
    Nat.add_sub_cancel_left, negative_bag h e (by omega) (by decide),
    NineSites.read_base _ _ _ (by omega : i < 105), NineSites.read_first]
  rfl

theorem realize_negative (h : IsPrimitiveRoot ξ 105) (e : ξ ^ 35 = root 3)
    (na : a ≠ 0) (nb : b ≠ 0) : ∃ n ≤ 700, Fits ξ (triple a b) n := by
  by_cases base : a ^ 105 = 1
  · obtain ⟨i,hi,ha⟩ := NineSites.inside h (by decide) (by decide : 3 * 35 = 105) na base
    rw [show triple a b = triple (ξ ^ i) b from by rw [triple, triple, ha]]
    exact base_full h e hi nb
  by_cases ext : b ^ 105 = 1
  · obtain ⟨j,hj,hb⟩ := NineSites.inside h (by decide) (by decide : 3 * 35 = 105) nb ext
    rw [triple_swap, show triple b a = triple (ξ ^ j) a from by rw [triple, triple, hb]]
    exact base_full h e hj na
  by_cases same : a ^ 105 = b ^ 105
  · obtain ⟨i,hi,hb⟩ := NineSites.rotation h (by decide) (by decide : 3 * 35 = 105) na nb same
    refine ⟨665+i,by omega,_,_,NineSites.spare na base,?_⟩
    rw [word, ite_eq_right (by omega : ¬ 665+i < 630), ite_eq_right (by omega : ¬ 665+i < 665),
      ite_eq_left (by omega : 665+i < 700), Nat.add_sub_cancel_left,
      negative_bag h e (by decide) (by omega),
      NineSites.read_add _ _ _ (by decide : 105 % 105 < 35) (by omega : 35+i ≤ 105),
      NineSites.read_first, triple, hb]
  refine ⟨700,le_rfl,a,b,⟨base,ext,same⟩,?_⟩
  change triple a b = bag ξ a b (negative 105 210)
  rw [negative_bag h e (by decide) (by decide), NineSites.read_first, NineSites.read_second]
  rfl

end ConductorDescent.Interval.Small.EightSites
