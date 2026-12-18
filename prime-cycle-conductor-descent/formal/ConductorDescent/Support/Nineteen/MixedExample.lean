module

public import ConductorDescent.Support.Nineteen.EightPentagons
import ConductorDescent.Support.Deletion
import ConductorDescent.Boundary.Splitting

/-!
# A mixed list with two marked entries
-/

public section

namespace ConductorDescent.Examples.AtNineteen

open Statements Statements.Order19 Boundary Finset
open scoped Classical

private theorem phase_letters {X : Multiset ℂ} {L : List CycleData}
    (split : Decomposes 35 X L) : AllLetters 35 X := by
  induction L generalizing X with
  | nil => simp [split.2,AllLetters]
  | cons c L ih =>
    obtain ⟨p,dv,hz,Y,rfl,tail⟩ := Decomposes.cons_iff.mp split
    intro z h
    rcases Multiset.mem_add.mp h with mem | mem
    · obtain ⟨a,ha⟩ := dv
      change z ^ 35 = 1
      have same : z ^ 35 = c.2 ^ 35 := by
        rw [ha,pow_mul,pow_mul,cycle_power p mem]
      exact same.trans hz
    exact ih tail z mem

/-- A genuine mixed splitting at conductor 35. The pentagon and the first
heptagon contain one. Each of the four other cycles has a different phase. -/
theorem mixed_splitting :
    ∃ X L, Decomposes 35 X L ∧ number 5 L = 1 ∧ number 7 L = 5 ∧
      2 ≤ X.count 1 ∧ (nonbasePhases 35 L).card = 4 ∧
      (∀ z ∈ nonbasePhases 35 L, IsPrimitiveRoot z 5) ∧
      deletedSevens 35 L = (7 : ℕ) • cycleBag 5 1 ∧
      X.map (deletePrimary 35 7) = (8 : ℕ) • cycleBag 5 1 := by
  let ω := root 5
  let L : List CycleData := [(5,1),(7,1),(7,ω^1),(7,ω^2),(7,ω^3),(7,ω^4)]
  let X := (L.map fun c => cycleBag c.1 c.2).sum
  have prim := root_primitive 5 (by decide)
  have del : Seven 35 := ⟨by decide,by decide,by decide⟩
  have pp : Nat.Prime 7 := by decide
  have split : Decomposes 35 X L := by
    have unit (j : ℕ) : ω ^ j ∈ roots 35 := letter_of_dvd del.five (letter_pow prim.pow_eq_one)
    refine ⟨fun c hc => ?_,rfl⟩
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_five,del.five,one_pow _⟩
    · exact ⟨pp,del.seven,one_pow _⟩
    all_goals exact ⟨pp,del.seven,unit _⟩
  have letters := phase_letters split
  have short : ∀ p ∈ L.map Prod.fst, p = 5 ∨ p = 7 := by simp [L]
  have one : number 5 L = 1 := rfl
  have five : number 7 L = 5 := rfl
  have nd : (cycleBag 7 1).Nodup :=
    Multiset.Nodup.map (cycle_entry_injective pp one_ne_zero) Finset.univ.nodup
  have hit := Multiset.count_eq_one_of_mem nd
    (cycle_mem (z := 1) pp one_ne_zero rfl)
  have count := count_fifth (show (1 : ℂ) ∈ roots 5 from one_pow _)
  have two : 2 ≤ X.count 1 := by
    simp only [X,L,List.map_cons,List.sum_cons,Multiset.count_add,count,hit]
    omega
  have im : imagesAt 35 7 L = cycleBag 5 1 := by
    have fix (j : ℕ) : deletePrimary 35 7 (ω ^ j) = ω ^ j :=
      keep_other_prime del.pos pp del.seven Nat.prime_five del.five (by decide)
        (letter_pow prim.pow_eq_one)
    rw [← full_alphabet prim]
    simp [imagesAt,L,delete_one,fix,ω,-pow_one]
    rfl
  have all : X.map (deletePrimary 35 7) = (8 : ℕ) • cycleBag 5 1 := by
    rw [del.projected letters split short,one,one_smul,im]
    exact (succ_nsmul' _ _).symm
  have eight : Interval.powerCount 7 1 X = 8 := by
    have h := del.power letters (show (1 : ℂ) ∈ roots 5 from one_pow 5)
    rw [one_pow,all,Multiset.count_nsmul,count] at h
    exact h
  have nh := (del.marked letters split short one two eight).2
  obtain ⟨_,four,p⟩ := del.four letters split five nh
  exact ⟨X,L,split,one,five,two,four,p,by rw [del.deleted split,im],all⟩

end ConductorDescent.Examples.AtNineteen
