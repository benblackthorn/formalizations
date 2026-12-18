module

public import ConductorDescent.SmallNorm.TernaryRows
import ConductorDescent.SmallNorm.Generators
import ConductorDescent.SmallNorm.PowerPartition

/-!
# The six inventories after seventh powering

Triangles and five-cycles retain their length. Seven-cycles become
seven equal entries. The punctured pentagons of the exceptional
row retain both cubic phases.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary

universe u

variable {G : Type u} [Fintype G] {A : G → ℂ} {k q : ℕ}

/-- Multisets of seventh powers of signed rows. -/
inductive Projected (k : ℕ) (X : Multiset ℂ) : Prop
  | triangles {a b c : ℂ} (ha : a ∈ roots k) (hb : b ∈ roots k) (hc : c ∈ roots k)
      (eq : X = puncture 3 1 + (cycleBag 3 a + (cycleBag 3 b + cycleBag 3 c)))
  | fifth {a : ℂ} (ha : a ∈ roots k) (eq : X = puncture 5 1 + Multiset.replicate 7 a)
  | seventh {a : ℂ} (ha : a ∈ roots k) (eq : X = Multiset.replicate 6 1 + cycleBag 5 a)
  | mixed {a b : ℂ} (ha : a ∈ roots k) (hb : b ∈ roots k)
      (eq : X = 1 ::ₘ (cycleBag 3 a + Multiset.replicate 7 b))
  | pentagons {a b : ℂ} (ha : a ∈ roots k) (hb : b ∈ roots k)
      (eq : X = 1 ::ₘ (cycleBag 5 a + cycleBag 5 b))
  | exceptional {a : ℂ} (ha : a ∈ roots k)
      (eq : X = puncture 5 (root 3) +
        (puncture 5 (root 3 ^ 2) + cycleBag 3 a))

private theorem preserved (p : q.Prime) (h : Nat.Coprime q 7) (a : ℂ) :
    (cycleBag q a).map (· ^ 7) = cycleBag q (a ^ 7) := by
  let : NeZero q := ⟨p.ne_zero⟩
  conv_rhs => rw [cycle_generator ((root_primitive q p.ne_zero).pow_of_coprime 7 h.symm)]
  rw [cycleBag, rowBag, rowBag, Multiset.map_map]
  simp only [Function.comp_def, mul_pow, pow_right_comm (root q) _ 7]

private theorem punctured (p : q.Prime) (h : Nat.Coprime q 7) (a : ℂ) :
    (puncture q a).map (· ^ 7) = puncture q (a ^ 7) := by
  have eq := preserved p h a
  rw [← recover_puncture p, Multiset.map_cons, ← recover_puncture p,
    Multiset.cons_inj_right] at eq
  exact eq

private theorem repeated (a : ℂ) :
    (puncture 7 a).map (· ^ 7) = Multiset.replicate 6 (a ^ 7) := by
  have eq := cycle_repeat (by decide : Nat.Prime 7) (dvd_refl 7) a
  rw [← recover_puncture (by decide : Nat.Prime 7), Multiset.map_cons,
    show 7 = 6 + 1 from rfl, Multiset.replicate_succ, Multiset.cons_inj_right] at eq
  exact eq

theorem Shape.project (form : Shape k (rowBag A)) :
    Projected k (rowBag (fun i => A i ^ 7)) := by
  have tp := (by decide : Nat.Prime 3)
  have fp := (by decide : Nat.Prime 5)
  have sp := (by decide : Nat.Prime 7)
  have triangle := preserved tp (by decide)
  have five := preserved fp (by decide)
  have seven := cycle_repeat sp (dvd_refl 7)
  rw [show rowBag (fun i => A i ^ 7) = (rowBag A).map (· ^ 7) by
    rw [rowBag, rowBag, Multiset.map_map]
    rfl]
  cases form with
  | triangles ha hb hc eq =>
    exact .triangles (letter_pow (j := 7) ha) (letter_pow (j := 7) hb)
      (letter_pow (j := 7) hc) (by simp only [eq, Multiset.map_add, punctured tp (by decide),
        one_pow, triangle])
  | fifth _ _ ha eq =>
    exact .fifth (letter_pow (j := 7) ha)
      (by rw [eq, Multiset.map_add, punctured fp (by decide), one_pow, seven])
  | seventh _ _ ha eq =>
    exact .seventh (letter_pow (j := 7) ha)
      (by rw [eq, Multiset.map_add, repeated, one_pow, five])
  | mixed _ ha hb eq =>
    exact .mixed (letter_pow (j := 7) ha) (letter_pow (j := 7) hb)
      (by rw [eq, Multiset.map_cons, one_pow, Multiset.map_add, triangle, seven])
  | pentagons _ ha hb eq =>
    exact .pentagons (letter_pow (j := 7) ha) (letter_pow (j := 7) hb)
      (by rw [eq, Multiset.map_cons, one_pow, Multiset.map_add, five, five])
  | exceptional _ ha eq =>
    have hp := root_primitive 3 (by decide)
    have left : root 3 ^ 7 = root 3 := by
      rw [← mod_power hp 7, show 7 % 3 = 1 from rfl, pow_one]
    have right : (root 3 ^ 2) ^ 7 = root 3 ^ 2 := by rw [pow_right_comm, left]
    exact .exceptional (letter_pow (j := 7) ha) (by
      rw [eq, Multiset.map_add, Multiset.map_add, punctured fp (by decide),
        punctured fp (by decide), triangle, right, left])

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
