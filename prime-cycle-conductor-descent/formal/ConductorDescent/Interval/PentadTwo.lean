module

public import ConductorDescent.Interval.PentadNormalize
public import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Sylow
import Mathlib.Algebra.BigOperators.Fin

/-!
# A quotient of order two

The subgroup has order nine. Its nonidentity elements therefore
come in inverse pairs.
-/

public section

namespace ConductorDescent.Interval.Pentad

open Digits Finset
open scoped Classical

universe u

/-- The two-element quotient written multiplicatively. -/
abbrev Two := Multiplicative (Fin 2)

/-- Its nonidentity point. -/
@[expose]
def other : Two := Multiplicative.ofAdd 1

theorem diff : other ≠ 1 := by decide

theorem twice : other * other = 1 := by decide

/-- The point corresponding to an internal or an external lag. -/
@[expose]
def point (out : Bool) : Two := if out then other else 1

theorem sum_two (f : Two → ℕ) : ∑ y, f y = f 1 + f other := by
  rw [← (Multiplicative.ofAdd : Fin 2 ≃ Two).sum_comp f,Fin.sum_univ_two]
  rfl

variable {G : Type u} [Fintype G] [Group G] {π : G →* Two}

/-- A quotient with nine sites in each fibre. -/
structure Halves (π : G →* Two) : Prop where
  onto : Function.Surjective π
  size : population π univ 1 = 9

theorem quotient (n : Fintype.card G = 18) : ∃ π : G →* Two, Halves π := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨H,h⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 3 (n := 2)
    (by rw [Nat.card_eq_fintype_card,n]; decide)
  have q : Nat.card (G ⧸ H) = 2 := by
    have e := H.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_eq_fintype_card,n,h] at e
    omega
  have : H.Normal := H.normal_of_index_eq_minFac_card (by
    rw [H.index_eq_card,q,Nat.card_eq_fintype_card,n]; decide)
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have s : Nat.card Two = 2 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_multiplicative,Fintype.card_fin]
  let e := mulEquivOfPrimeCardEq q s
  let π := e.toMonoidHom.comp (QuotientGroup.mk' H)
  have onto : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective H)
  refine ⟨π,onto,?_⟩
  have r := card_quotient onto
  rw [n,Fintype.card_multiplicative,Fintype.card_fin] at r
  omega

theorem Halves.count (h : Halves π) (out : Bool) :
    (Even.lifts π (point out)).card = if out then 9 else 8 := by
  rw [Even.count h.onto,h.size]
  cases out <;> simp [point,diff]

theorem Halves.paired (h : Halves π) {t : G} (ht : t ∈ Even.lifts π 1) : t ≠ t⁻¹ := by
  obtain ⟨ne,m⟩ := Even.mem_lifts.mp ht
  intro eq
  have order : Nat.card π.ker = 9 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rw [← h.size,population]
    apply congrArg Finset.card
    ext; simp
  let u : π.ker := ⟨t,MonoidHom.mem_ker.mpr m⟩
  have nine : u^9 = 1 := by rw [← order]; exact pow_card_eq_one'
  have sq : u*u = 1 := Subtype.ext (show t*t = 1 from by
    calc t*t = t*t⁻¹ := congrArg (t * ·) eq
         _ = 1 := mul_inv_cancel t)
  rw [show 9 = 2*4+1 by decide,pow_succ,pow_mul,pow_two,sq,one_pow,one_mul] at nine
  exact ne (congrArg Subtype.val nine)

/-- The row of labels at one point of the quotient. -/
@[expose]
noncomputable def line (π : G →* Two) (A : G → Fin 5) (y : Two) : Row := Row.ofFn (table π A y)

/-- The two populations to feed to the bisection test. -/
@[expose]
noncomputable def pack (π : G →* Two) (A : G → Fin 5) : Pair :=
  (line π A 1,line π A other)

theorem pack_total (π : G →* Two) (A : G → Fin 5) :
    (pack π A).1.plus (pack π A).2 = inventory A := by
  apply Row.get_injective
  funext i
  simp only [pack,line,inventory,Row.get_plus,Row.get_ofFn,← sum_two (fun y => table π A y i),
    table_total]

theorem line_size (h : Halves π) (A : G → Fin 5) (y : Two) :
    ∑ i, (line π A y).get i = 9 := by
  simp only [line,Row.get_ofFn,table_size,population_equal h.onto,h.size]

end ConductorDescent.Interval.Pentad
