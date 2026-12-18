module

public import ConductorDescent.Interval.SignedLayout
import ConductorDescent.Interval.Realization

/-!
# Assigning the sites of a signed triple

Match equal letters before removing the marked occurrence. This also
works when a letter belongs to several blocks.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u v

variable {k p q s : ℕ} {G : Type u} [Fintype G] {A : G → ℂ} {a : Fin 3 → ℂ}

private theorem arrange {H : Type v} [Fintype H] (Y : H → ℂ)
    (pr : ∀ i, (sizes p q i).Prime) (nz : ∀ i, a i ≠ 0)
    (eq : rowBag Y = Multiset.replicate s 1 + ∑ i, cycleBag (sizes p q i) (a i)) :
    ∃ f : H → Option (Fin 3),
      (univ.filter fun x => f x = none).card = s ∧
      (∀ x, f x = none → Y x = 1) ∧
      (∀ i x, f x = some i → Y x ^ sizes p q i = a i ^ sizes p q i) ∧
      (∀ i, (univ.filter fun x => f x = some i).card ≤ sizes p q i) ∧
      (∀ i x y, f x = some i → f y = some i → Y x = Y y → x = y) := by
  let d := fun j : Option (Fin 3) => j.elim s (sizes p q)
  let g : (j : Option (Fin 3)) → Fin (d j) → ℂ
    | none, _ => 1
    | some i, l => a i * root (sizes p q i) ^ l.val
  let I := Σ j, Fin (d j)
  let W := fun x : I => g x.1 x.2
  have bags : rowBag Y = rowBag W := by
    rw [eq]
    ext z
    rw [Multiset.count_add,Multiset.count_sum',count_rowBag,occurrences,card_filter,
      Fintype.sum_sigma,Fintype.sum_option]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => ?_)
    · change _ = ∑ _ : Fin s, if (1 : ℂ) = z then 1 else 0
      simp [Multiset.count_replicate,eq_comm]
    rw [cycleBag,count_rowBag,occurrences,card_filter]
    rfl
  obtain ⟨e,act⟩ := match_bags bags
  let f (x : H) := (e x).1
  have size (i) : (univ.filter fun x => f x = i).card = d i := by
    rw [card_filter]
    have h := Equiv.sum_comp e (fun y : I => if y.1 = i then (1 : ℕ) else 0)
    rw [Fintype.sum_sigma] at h
    refine h.trans ?_
    refine Eq.trans ?_ ((sum_ite_eq' univ i d).trans (ite_eq_left (mem_univ i)))
    apply sum_congr rfl
    intro j _
    change (∑ _ : Fin (d j), if j = i then 1 else 0) = _
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_ite,mul_one,mul_zero]
  refine ⟨f,size none,?_,?_,fun i => (size (some i)).le,?_⟩
  · intro x h
    rw [← act]
    change (e x).1 = none at h
    generalize e x = y at h ⊢
    obtain ⟨j,l⟩ := y
    change j = none at h
    subst j
    rfl
  · intro i x h
    rw [← act]
    change (e x).1 = some i at h
    generalize e x = y at h ⊢
    obtain ⟨j,l⟩ := y
    change j = some i at h
    subst j
    apply cycle_power (pr i)
    exact Multiset.mem_map.mpr ⟨l,mem_univ_val _,rfl⟩
  intro i x y hx hy same
  apply e.injective
  rw [← act,← act] at same
  change (e x).1 = some i at hx
  change (e y).1 = some i at hy
  generalize e x = X at hx same ⊢
  generalize e y = Z at hy same ⊢
  obtain ⟨j,b⟩ := X
  obtain ⟨l,c⟩ := Z
  change j = some i at hx
  change l = some i at hy
  subst j l
  exact congrArg (Sigma.mk (some i)) (cycle_entry_injective (pr i) (nz i) same)

theorem layout (hk : 0 < k) (row : IsRow k A) (sh : Shape (Fintype.card G) p q s)
    (ha : ∀ i, a i ∈ roots k)
    (bags : (s = 0 ∧ {1} + rowBag A = ∑ i, cycleBag (sizes p q i) (a i)) ∨
      (s = 1 ∧ rowBag A = {1} + ∑ i, cycleBag (sizes p q i) (a i))) :
    ∃ L : Layout k A, L.p = p ∧ L.q = q ∧ L.s = s := by
  have pr (i) : (sizes p q i).Prime := by
    rcases sh.only i with h | h <;> rw [h] <;> decide
  have nz (i) := letter_ne_zero hk.ne' (ha i)
  rcases bags with ⟨rfl,eq⟩ | ⟨rfl,eq⟩
  · have h : rowBag (completedRow A) = Multiset.replicate 0 1 +
        ∑ i, cycleBag (sizes p q i) (a i) := by
      rw [Assembly.completed,Multiset.replicate_zero,zero_add,← Multiset.singleton_add,eq]
    obtain ⟨f,e,one,fixed,width,inj⟩ := arrange _ pr nz h
    have bound (i : Option (Fin 3)) : (univ.filter fun x : G => f (some x) = i).card ≤
        (univ.filter fun x => f x = i).card := by
      apply card_le_card_of_injOn some
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
      exact Option.some_injective G |>.injOn
    exact ⟨⟨p,q,0,sh,row,a,ha,fun x => f (some x),Nat.eq_zero_of_le_zero ((bound none).trans e.le),
      fun x => one (some x),
      fun i x => fixed i (some x),fun i => (bound _).trans (width i),
      fun i x y hx hy eq => Option.some.inj (inj i (some x) (some y) hx hy eq)⟩,rfl,rfl,rfl⟩
  obtain ⟨f,e,one,fixed,width,inj⟩ := arrange (s := 1) A pr nz (by simpa using eq)
  exact ⟨⟨p,q,1,sh,row,a,ha,f,e,one,fixed,width,inj⟩,rfl,rfl,rfl⟩

end ConductorDescent.Interval.SignedEven
