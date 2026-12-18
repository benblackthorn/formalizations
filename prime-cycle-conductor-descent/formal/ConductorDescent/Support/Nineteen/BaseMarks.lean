module

public import ConductorDescent.Support.Nineteen.ProjectedCycles
import ConductorDescent.Support.Nineteen.SingleNineteen
import ConductorDescent.Boundary.Splitting

/-!
# The two marked corrections and the four remaining phases
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

open ConductorDescent.Interval

variable {k : ℕ} {X : Multiset ℂ} {L : List CycleData}

theorem count_fifth {z : ℂ} (hz : z ∈ roots 5) :
    (cycleBag 5 1).count z = 1 := by
  have nd : (cycleBag 5 1).Nodup :=
    Multiset.Nodup.map (cycle_entry_injective Nat.prime_five one_ne_zero) Finset.univ.nodup
  exact Multiset.count_eq_one_of_mem nd
    (cycle_mem Nat.prime_five one_ne_zero (by rw [one_pow]; exact hz))

namespace Seven

variable (h : Seven k)
include h

private theorem base_budget (letters : AllLetters 35 X) (split : Decomposes k X L)
    (short : ∀ p ∈ L.map Prod.fst, p = 5 ∨ p = 7) :
    X.count 1 + (L.filter fun c => decide (c.1 = 5 ∧ ¬ Base c)).length =
      number 5 L + (imagesAt k 7 L).count 1 := by
  induction L generalizing X with
  | nil => simp [split.2,number,imagesAt]
  | cons c L ih =>
    have z := h.phase letters split (List.mem_cons_self)
    obtain ⟨pp,_,hz,Y,rfl,tail⟩ := Decomposes.cons_iff.mp split
    have rest := ih (fun y hy => letters y (Multiset.mem_add.mpr (.inr hy))) tail
      (fun p hp => short p (List.mem_cons_of_mem _ hp))
    have nd : (cycleBag c.1 c.2).Nodup :=
      Multiset.Nodup.map (cycle_entry_injective pp (letter_ne_zero h.pos.ne' hz))
        Finset.univ.nodup
    have count : (cycleBag c.1 c.2).count 1 = if Base c then 1 else 0 := by
      split
      · exact Multiset.count_eq_one_of_mem nd ‹Base c›
      exact Multiset.count_eq_zero_of_notMem ‹¬ Base c›
    rw [Multiset.count_add,count]
    rcases short c.1 (by simp) with e | e
    · by_cases hc : Base c <;> simp [number,imagesAt,e,hc] at rest ⊢ <;> omega
    have eq : 1 = deletePrimary k 7 c.2 ↔ Base c := by
      rw [eq_comm,h.base z,Base,e]
    have im : imagesAt k 7 (c :: L) = deletePrimary k 7 c.2 ::ₘ imagesAt k 7 L :=
      by simp [imagesAt,e]
    rw [im,Multiset.count_cons,if_congr eq rfl rfl]
    by_cases hc : Base c <;> simp [number,e,hc] at rest ⊢ <;> omega

theorem marked (letters : AllLetters 35 X) (split : Decomposes k X L)
    (short : ∀ p ∈ L.map Prod.fst, p = 5 ∨ p = 7)
    (one : number 5 L = 1) (two : 2 ≤ X.count 1) (eight : powerCount 7 1 X = 8) :
    (∀ c ∈ L, c.1 = 5 → Base c) ∧ (imagesAt k 7 L).count 1 = 1 := by
  have eq := h.power letters (show (1 : ℂ) ∈ roots 5 from one_pow 5)
  rw [one_pow,eight,h.projected letters split short,one,one_smul,Multiset.count_add,
    count_fifth (one_pow 5),Multiset.count_nsmul] at eq
  refine ⟨?_,by omega⟩
  have budget := h.base_budget letters split short
  intro c hc five
  by_contra miss
  have mem : c ∈ L.filter (fun a => decide (a.1 = 5 ∧ ¬ Base a)) :=
    List.mem_filter.mpr ⟨hc,decide_eq_true ⟨five,miss⟩⟩
  have := List.length_pos_of_mem mem
  omega

theorem separate (letters : AllLetters 35 X) (split : Decomposes k X L) :
    nonbasePhases k L = (imagesAt k 7 L).filter (· ≠ 1) := by
  induction L generalizing X with
  | nil => rfl
  | cons c L ih =>
    have z := h.phase letters split (List.mem_cons_self)
    obtain ⟨_,_,_,Y,rfl,tail⟩ := Decomposes.cons_iff.mp split
    have rest := ih (fun y hy => letters y (Multiset.mem_add.mpr (.inr hy))) tail
    by_cases e : c.1 = 7
    · have eq : deletePrimary k 7 c.2 = 1 ↔ Base c := by rw [h.base z,Base,e]
      by_cases hc : Base c <;>
        simp [nonbasePhases,imagesAt,e,eq,hc] at rest ⊢ <;> exact rest
    simp [nonbasePhases,imagesAt,e] at rest ⊢
    exact rest

theorem four (letters : AllLetters 35 X) (split : Decomposes k X L)
    (five : number 7 L = 5) (one : (imagesAt k 7 L).count 1 = 1) :
    imagesAt k 7 L = 1 ::ₘ nonbasePhases k L ∧
      (nonbasePhases k L).card = 4 ∧
      ∀ z ∈ nonbasePhases k L, IsPrimitiveRoot z 5 := by
  rw [h.separate letters split]
  have e := Multiset.filter_add_not (· = 1) (imagesAt k 7 L)
  rw [Multiset.filter_eq',one,Multiset.replicate_one,Multiset.singleton_add] at e
  refine ⟨e.symm,?_,?_⟩
  · have len := congrArg Multiset.card e
    rw [Multiset.card_cons,image_count,five] at len
    change ((imagesAt k 7 L).filter (· ≠ 1)).card + 1 = 5 at len
    omega
  intro z hz
  obtain ⟨mem,ne⟩ := Multiset.mem_filter.mp hz
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (show z ∈
    (L.filter fun c => c.1 == 7).map (fun c => deletePrimary k 7 c.2) from mem)
  exact isPrimitiveRoot_of_mem_nthRootsFinset Nat.prime_five
    ((Polynomial.mem_nthRootsFinset (by decide : 0 < 5) (1 : ℂ)).mpr
      (h.fifth (h.phase letters split (List.mem_filter.mp hc).1))) ne

end Seven

end Order19

end ConductorDescent.Statements
