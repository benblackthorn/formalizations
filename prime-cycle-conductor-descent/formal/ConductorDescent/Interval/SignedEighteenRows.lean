module

public import ConductorDescent.Interval.SignedBlocks
public import ConductorDescent.Interval.PentadEnd

/-!
# Two inventories from each signed triple at eighteen

Both readings are ordinary power maps. If fifth label zero is absent,
the marked site must have been deleted from the five-cycle.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary SmallNorm Pentad
open scoped Classical

universe u

variable {k : ℕ} {G : Type u} [Fintype G] {A : G → ℂ} {a : G → Fin 5} {c : G → Fin 7}

private theorem five (hk : 0 < k) {x : ℂ} (hx : x ∈ roots k)
    (e : (x ^ 7) ^ 5 = 1) (i : Fin 5) : powerCount 7 (value i) (cycleBag 5 x) = 1 :=
  through hk (by decide) (by decide) hx e (value_mem i)

private theorem seven (hk : 0 < k) {x : ℂ} (hx : x ∈ roots k)
    (e : (x ^ 5) ^ 7 = 1) (i : Fin 7) : powerCount 5 (value i) (cycleBag 7 x) = 1 :=
  through hk (by decide) (by decide) hx e (value_mem i)

theorem Eighteen.fifth (r : Eighteen k A) (hk : 0 < k) (h : Reads 7 A a) : Inventory a := by
  rcases r with neg | ⟨X,eq,pos⟩
  · obtain ⟨_,x,hx,_,⟨_,_,y,hy,z,hz,rfl⟩,eq⟩ := neg
    have m := h.marked
    rw [eq] at m
    have e := m x (by simp [origin hk (by decide : Nat.Prime 5) hx])
    obtain ⟨j,u⟩ := index (m y (by simp [origin hk (by decide : Nat.Prime 7) hy]))
    obtain ⟨l,v⟩ := index (m z (by simp [origin hk (by decide : Nat.Prime 7) hz]))
    refine .inl ⟨j,l,Row.get_injective (funext fun i => ?_)⟩
    have count := h.marked_count i
    simp only [eq,powerCount_add,five hk hx e,count_full (by decide : Nat.Prime 7) (dvd_refl 7),
      u,v,value_inj.eq_iff,eq_comm (a := j) (b := i),eq_comm (a := l) (b := i)] at count
    have base : (Row.mk 0 1 1 1 1).get i = if i = 0 then 0 else 1 :=
      (by decide : ∀ i, (Row.mk 0 1 1 1 1).get i = if i = 0 then 0 else 1) i
    rw [inventory,Row.get_ofFn,Row.negative,Row.get_plus,Row.get_plus,base,Row.get_block,
      Row.get_block]
    by_cases h0 : i = 0 <;> simp [h0] at count ⊢ <;> omega
  obtain ⟨_,x,hx,_,⟨_,_,y,hy,z,hz,rfl⟩,rfl⟩ := pos
  have m := h.extra eq
  have e := m x (by simp [origin hk (by decide : Nat.Prime 5) hx])
  have f := m y (by simp [origin hk (by decide : Nat.Prime 5) hy])
  obtain ⟨j,u⟩ := index (m z (by simp [origin hk (by decide : Nat.Prime 7) hz]))
  refine .inr ⟨j,Row.get_injective (funext fun i => ?_)⟩
  have base : (Row.mk 3 2 2 2 2).get i = if i = 0 then 3 else 2 :=
    (by decide : ∀ i, (Row.mk 3 2 2 2 2).get i = if i = 0 then 3 else 2) i
  simp only [inventory,Row.get_ofFn,h.extra_count eq,powerCount_add,five hk hx e,five hk hy f,
    count_full (by decide : Nat.Prime 7) (dvd_refl 7),u,value_inj.eq_iff,
    eq_comm (a := j) (b := i),Row.positive,Row.get_plus,base,Row.get_block]
  split <;> omega

theorem Eighteen.seventh (r : Eighteen k A) (hk : 0 < k) (h : Reads 7 A a)
    (g : Reads 5 A c) (zero : (inventory a).get 0 = 0) : Seventh c := by
  rw [inventory,Row.get_ofFn,← h.count,value_zero] at zero
  rcases r with neg | ⟨X,eq,_⟩
  · obtain ⟨_,x,hx,_,⟨_,_,y,hy,z,hz,rfl⟩,eq⟩ := neg
    have m := g.marked
    rw [eq] at m
    have u := m y (by simp [origin hk (by decide : Nat.Prime 7) hy])
    have v := m z (by simp [origin hk (by decide : Nat.Prime 7) hz])
    have mem : 1 ∈ cycleBag 5 x := by
      have mark : 1 ∈ {1} + rowBag A := by simp
      rw [eq] at mark
      rcases Multiset.mem_add.mp mark with hit | hit
      · exact hit
      have hi := Multiset.count_pos.mpr (Multiset.mem_map_of_mem (· ^ 7) hit)
      rw [one_pow] at hi
      have f := h.marked x (by rw [eq]; simp [origin hk (by decide : Nat.Prime 5) hx])
      have n := h.marked_count 0
      rw [← h.count,value_zero,zero,eq,powerCount_add,← value_zero (p := 5),five hk hx f,
        value_zero] at n
      change 0 < powerCount 7 1 _ at hi
      simp at n
      omega
    have xp : x ^ 5 = 1 := (cycle_power (by decide) mem).symm.trans (one_pow _)
    refine ⟨0,fun i => ?_⟩
    have n := g.marked_count i
    simp only [eq,powerCount_add,count_full (by decide : Nat.Prime 5) (dvd_refl 5),xp,
      value_one,seven hk hy u,seven hk hz v] at n
    by_cases h0 : i = 0 <;> simp [h0] at n ⊢ <;> omega
  rw [eq,powerCount_add] at zero
  simp [powerCount] at zero

end ConductorDescent.Interval.SignedEven
