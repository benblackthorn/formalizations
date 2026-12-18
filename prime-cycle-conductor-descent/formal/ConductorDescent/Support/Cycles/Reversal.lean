module

public import ConductorDescent.Support.Cycles.Lists
import ConductorDescent.ShortSums.Bags
import Mathlib.GroupTheory.OrderOfElement

/-!
# Opposite lags with conjugate cycle lists

An enumeration chooses one member of each inverse pair. Conjugate its
whole splitting to obtain the splitting at the other lag.
-/

public section

namespace ConductorDescent

open Boundary

universe u

variable {k : ℕ} {X : Multiset ℂ} {L : List CycleData}

private theorem reindex {I : Type u} [Fintype I] (e : I ≃ I) (W : I → ℂ) :
    rowBag (W ∘ e) = rowBag W := by
  rw [rowBag,← Multiset.map_map,Multiset.map_univ_val_equiv]
  rfl

theorem Boundary.conjugate_cycle (q : ℕ) (a : ℂ) :
    (cycleBag q a).map star = cycleBag q (star a) := by
  by_cases z : q = 0
  · subst q
    simp [cycleBag,rowBag]
  let : NeZero q := ⟨z⟩
  have power (i : Fin q) : star (root q ^ i.val) = root q ^ (-i).val := by
    rw [star_eq_inv z (letter_pow (show IsLetter q (root q) from
      (root_primitive q z).pow_eq_one)),Fin.val_neg]
    split
    · subst i
      simp
    rw [pow_sub_of_lt _ i.isLt,(root_primitive q z).pow_eq_one,one_mul]
  rw [cycleBag, cycleBag, ← reindex (Equiv.neg (Fin q)) (fun i => star a * root q ^ i.val)]
  simp only [rowBag, Multiset.map_map, Function.comp_def, star_mul, power, Equiv.neg_apply,
    mul_comm]

/-- The length stays fixed under conjugation. -/
@[expose]
noncomputable def conjugateCycle (c : CycleData) : CycleData := (c.1,star c.2)

theorem Decomposes.conjugate (h : Decomposes k X L) :
    Decomposes k (X.map star) (L.map conjugateCycle) := by
  induction L generalizing X with
  | nil =>
    rw [h.2]
    simp [Decomposes]
  | cons c L ih =>
    obtain ⟨p,d,a,Y,rfl,tail⟩ := cons_iff.mp h
    rw [List.map_cons,cons_iff,Multiset.map_add,conjugate_cycle]
    refine ⟨p,d,?_,_,rfl,ih tail⟩
    change (star c.2)^k = 1
    rw [← star_pow,a,star_one]

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

private theorem inverse_products (A : G → ℂ) (t : G) :
    products t⁻¹ A = (products t A).map star := by
  rw [products,products,← reindex (Equiv.mulRight t)
    (fun i => A i * star (A (i * t⁻¹)))]
  simp only [rowBag,Multiset.map_map,Function.comp_def,Equiv.coe_mulRight,mul_inv_cancel_right,
    star_mul,star_star]

theorem Boundary.conjugate_corrected (A B : G → ℂ) (t : G) :
    rowBag (correctedList A B t⁻¹) = (rowBag (correctedList A B t)).map star := by
  rw [ShortSums.corrected_bag,ShortSums.corrected_bag,inverse_products,inverse_products]
  rw [show ({1,1} : Multiset ℂ) = 1 ::ₘ {1} from rfl]
  simp only [Multiset.map_add,Multiset.map_cons,Multiset.map_singleton,star_one]

private theorem paired {t : G} (odd : Odd (Fintype.card G)) (ne : t ≠ 1) :
    t ≠ t⁻¹ := by
  intro ht
  have eq : t^2 = 1 := (pow_two t).trans ((congrArg (t * ·) ht).trans (mul_inv_cancel t))
  have dv := orderOf_dvd_of_pow_eq_one eq
  have bad := (Nat.dvd_prime Nat.prime_two).mp dv
  have even := bad.resolve_left (fun e => ne (orderOf_eq_one_iff.mp e))
  have d := orderOf_dvd_card (x := t)
  rw [even] at d
  exact odd.not_two_dvd_nat d

/-- The identity carries the empty list. All nonidentity lags use complete
splittings and opposite choices agree occurrence by occurrence. -/
theorem paired_lists (odd : Odd (Fintype.card G))
    (h : ∀ t, t ≠ 1 → Cycles k (rowBag (correctedList A B t))) :
    ∃ R : G → List CycleData, R 1 = [] ∧ LagLists k A B R ∧
      ∀ t, R t⁻¹ = (R t).map conjugateCycle := by
  classical
  have chooseOne (t : G) :
      ∃ L, t ≠ 1 → Decomposes k (rowBag (correctedList A B t)) L := by
    by_cases ne : t = 1
    · exact ⟨[],fun hn => (hn ne).elim⟩
    obtain ⟨L,hl⟩ := (h t ne).decomposes
    exact ⟨L,fun _ => hl⟩
  choose L ok using chooseOne
  let e := Fintype.equivFin G
  let R := fun t : G =>
    if t = 1 then [] else if e t < e t⁻¹ then L t else (L t⁻¹).map conjugateCycle
  refine ⟨R,by simp [R],?_,?_⟩
  · intro t ne
    dsimp only [R]
    rw [ite_eq_right ne]
    split
    · exact ok _ ne
    have c := (ok _ (inv_ne_one.mpr ne)).conjugate
    rwa [← conjugate_corrected,inv_inv] at c
  intro t
  by_cases ne : t = 1
  · simp [ne,R]
  have diff := e.injective.ne (paired odd ne)
  rcases lt_or_gt_of_ne diff with lt | gt
  · simp [R,ne,lt,lt.not_gt]
  have rev : conjugateCycle ∘ conjugateCycle = id := by
    funext c
    simp [conjugateCycle]
  simp [R,ne,gt,gt.not_gt,List.map_map,rev]

end ConductorDescent
