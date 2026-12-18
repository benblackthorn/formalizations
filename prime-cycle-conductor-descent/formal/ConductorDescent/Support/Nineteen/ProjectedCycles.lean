module

public import ConductorDescent.Support.Nineteen.EraseCycles
import ConductorDescent.SmallNorm.PuncturedCycles
public import ConductorDescent.Support.Cycles.Counts
import ConductorDescent.Support.Deletion
import ConductorDescent.Boundary.Splitting

/-!
# Projection of a mixed splitting on the thirty-fifth roots
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

/-- The divisibilities required to delete seven on the thirty-fifth roots. -/
structure Seven (k : ℕ) : Prop where
  pos : 0 < k
  five : 5 ∣ k
  seven : 7 ∣ k

namespace Seven

open ConductorDescent.Interval

variable {k : ℕ} {z : ℂ} {L : List CycleData} {X : Multiset ℂ}
variable (h : Seven k)
include h

theorem fifth (hz : z ∈ roots 35) : deletePrimary k 7 z ∈ roots 5 := by
  have eq : (z ^ (5 : ℕ)) ^ 7 = (1 : ℂ) ^ 7 := by rw [← pow_mul,one_pow]; exact hz
  change (deletePrimary k 7 z) ^ 5 = 1
  rw [← delete_pow,deleted_equal h.pos (by decide) h.seven one_ne_zero eq,delete_one]

theorem seventh (hz : z ∈ roots 35) : (deletePrimary k 7 z) ^ 7 = z ^ 7 := by
  rw [← delete_pow]
  apply keep_other_prime h.pos (by decide) h.seven Nat.prime_five h.five (by decide)
  change (z ^ (7 : ℕ)) ^ 5 = 1
  rw [← pow_mul]
  exact hz

theorem base (hz : z ∈ roots 35) :
    deletePrimary k 7 z = 1 ↔ 1 ∈ cycleBag 7 z := by
  have e : Nat.Prime 7 := by decide
  constructor
  · intro eq
    exact cycle_mem e (letter_ne_zero (by decide) hz)
      (by rw [← h.seventh hz,eq])
  intro hz'
  rw [deleted_equal h.pos e h.seven one_ne_zero (cycle_power e hz').symm,delete_one]

theorem power (letters : AllLetters 35 X) (hz : z ∈ roots 5) :
    powerCount 7 (z ^ 7) X = (X.map (deletePrimary k 7)).count z := by
  have eq {a b : ℂ} (ha : a ∈ roots 5) (hb : b ∈ roots 5) (e : a ^ 7 = b ^ 7) :
      a = b := by
    have inv {x : ℂ} (hx : x ∈ roots 5) : (x ^ (7 : ℕ)) ^ 3 = x := by
      rw [← pow_mul,show 7 * 3 = 5 * 4 + 1 by decide,pow_succ,pow_mul,hx,one_pow,one_mul]
    exact (inv ha).symm.trans (by rw [e,inv hb])
  induction X using Multiset.induction_on with
  | empty => simp [powerCount]
  | @cons a X ih =>
    have ha := letters a (by simp)
    have tail := ih (fun b hb => letters b (Multiset.mem_cons_of_mem hb))
    have same : z ^ 7 = a ^ 7 ↔ z = deletePrimary k 7 a := by
      rw [← h.seventh ha]
      exact ⟨eq hz (h.fifth ha),fun e => by rw [e]⟩
    simp only [powerCount,Multiset.map_cons,Multiset.count_cons,same] at tail ⊢
    rw [tail]

theorem phase {c : CycleData} (letters : AllLetters 35 X) (split : Decomposes k X L)
    (hc : c ∈ L) : c.2 ∈ roots 35 := by
  have p := split.1 c hc
  exact letters _ (Multiset.mem_of_le (split.part hc)
    (cycle_mem p.1 (letter_ne_zero h.pos.ne' p.2.2) rfl))

theorem projected (letters : AllLetters 35 X) (split : Decomposes k X L)
    (short : ∀ p ∈ L.map Prod.fst, p = 5 ∨ p = 7) :
    X.map (deletePrimary k 7) =
      number 5 L • cycleBag 5 1 + 7 • imagesAt k 7 L := by
  induction L generalizing X with
  | nil => simp [split.2,number,imagesAt]
  | cons c L ih =>
    have z := h.phase letters split (List.mem_cons_self)
    obtain ⟨_,_,hz,Y,rfl,tail⟩ := Decomposes.cons_iff.mp split
    have rest := ih (fun y hy => letters y (Multiset.mem_add.mpr (.inr hy))) tail
      (fun p hp => short p (List.mem_cons_of_mem _ hp))
    rw [Multiset.map_add,rest]
    rcases short c.1 (by simp) with e | e
    · have same := SmallNorm.same_cycle Nat.prime_five
        (letter_ne_zero (by decide) (h.fifth z)) one_ne_zero
        ((show (deletePrimary k 7 c.2) ^ 5 = 1 from h.fifth z).trans (one_pow 5).symm)
      rw [e,delete_other_cycle h.pos (by decide) h.seven Nat.prime_five h.five (by decide),
        same]
      simp [number,imagesAt,e,add_smul]
      ac_rfl
    rw [e,delete_cycle h.pos (by decide) h.seven (letter_ne_zero h.pos.ne' hz)]
    rw [← Multiset.nsmul_singleton]
    have im : imagesAt k 7 (c :: L) = {deletePrimary k 7 c.2} + imagesAt k 7 L :=
      by simp [imagesAt,e]
    rw [im,smul_add]
    rw [add_left_comm]
    simp [number,e]

end Seven

end Order19

end ConductorDescent.Statements
