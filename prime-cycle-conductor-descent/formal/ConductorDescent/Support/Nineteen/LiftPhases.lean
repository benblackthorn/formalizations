module

public import ConductorDescent.Support.Nineteen.SevenPhases
import ConductorDescent.Interval.NineteenShort
import ConductorDescent.Boundary.Splitting
import ConductorDescent.Interval.Test
import ConductorDescent.Applications.RootPowers
import ConductorDescent.Support.Nineteen.SingleNineteen

/-!
# Choosing projected words and lifting the nonidentity phases
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

open Interval.Nineteen (Layout)
open ConductorDescent.Interval

variable {k : ℕ} {ω : ℂ} {A B : Row} {R : Lags} {D : Profiles} {t : Time}

theorem full_alphabet (prim : IsPrimitiveRoot ω 5) :
    1 ::ₘ ({1,2,3,4} : Multiset Digit).map (fun j => ω ^ j.val) = cycleBag 5 1 := by
  let U : Multiset Digit := {0,1,2,3,4}
  let f := fun j : Digit => ω ^ j.val
  have inj : Function.Injective f := fun i j e => Fin.ext (prim.pow_inj i.isLt j.isLt e)
  have nodup : (U.map f).Nodup := Multiset.Nodup.map inj (by decide)
  have eq : U.map f = cycleBag 5 1 := by
    apply Multiset.eq_of_le_of_card_le _ (by simp [U])
    apply (Multiset.le_iff_subset nodup).mpr
    intro z hz
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    exact cycle_mem Nat.prime_five one_ne_zero
      (by simp only [f,pow_right_comm ω i.val 5,prim.pow_eq_one,one_pow])
  simpa [U,f] using eq

private theorem lift_phases (prim : IsPrimitiveRoot ω 5) {X : Multiset ℂ}
    (h : ∀ z ∈ X, IsPrimitiveRoot z 5) :
    ∃ U : Multiset Digit, U.map (fun j => ω ^ j.val) = X := by
  induction X using Multiset.induction_on with
  | empty => exact ⟨0,rfl⟩
  | @cons z X ih =>
    obtain ⟨i,hi,e⟩ := prim.eq_pow_of_pow_eq_one (h z (by simp)).pow_eq_one
    obtain ⟨U,hu⟩ := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    exact ⟨⟨i,hi⟩ ::ₘ U,by rw [Multiset.map_cons,hu]; exact congrArg (· ::ₘ X) e⟩

theorem InverseLags.encodings (lags : InverseLags k A B R) (layout : Layout k A B)
    (mixed : UsesSeven R) (prim : IsPrimitiveRoot ω 5) :
    ∃ w v D, Encodes k ω A w ∧ Encodes k ω B v ∧ FromLags k R ω D := by
  obtain ⟨del,ha,hb⟩ := lags.confined layout mixed
  obtain ⟨w,ea⟩ := row_exponents prim (W := deletePrimary k 7 ∘ A) fun x => del.fifth (ha x)
  obtain ⟨v,eb⟩ := row_exponents prim (W := deletePrimary k 7 ∘ B) fun x => del.fifth (hb x)
  have entry (t : Time) : ∃ U : Multiset Digit,
      (number 7 (R t) = 0 → U = {1,2,3,4}) ∧
      (0 < number 7 (R t) → U.map (fun j => ω ^ j.val) = nonbasePhases k (R t)) := by
    rcases Nat.eq_zero_or_pos (number 7 (R t)) with h | h
    · exact ⟨{1,2,3,4},fun _ => rfl,fun hn => (hn.ne' h).elim⟩
    obtain ⟨U,e⟩ := lift_phases prim (lags.four layout h).2.2.2
    exact ⟨U,fun hn => (h.ne' hn).elim,fun _ => e⟩
  choose D hD using entry
  exact ⟨w,v,D,ea,eb,fun u _ => hD u⟩

theorem FromLags.support (fromLags : FromLags k R ω D) (lags : InverseLags k A B R)
    (layout : Layout k A B) (ne : t ≠ 1) : (D t).card = 4 ∧ 0 ∉ D t := by
  rcases Nat.eq_zero_or_pos (number 7 (R t)) with h | h
  · rw [(fromLags t ne).1 h]
    decide
  obtain ⟨_,_,size,prim⟩ := lags.four layout h
  rw [← (fromLags t ne).2 h,Multiset.card_map] at size
  refine ⟨size,fun hz => ?_⟩
  have mem : 1 ∈ nonbasePhases k (R t) := by
    rw [← (fromLags t ne).2 h]
    exact Multiset.mem_map.mpr ⟨0,hz,pow_zero ω⟩
  exact (prim 1 mem).ne_one (by decide) rfl

theorem FromLags.corrected (fromLags : FromLags k R ω D) (lags : InverseLags k A B R)
    (layout : Layout k A B) (mixed : UsesSeven R) (prim : IsPrimitiveRoot ω 5)
    (ne : t ≠ 1) :
    (rowBag (correctedList A B t)).map (deletePrimary k 7) =
      cycleBag 5 1 + 7 • (1 ::ₘ (D t).map (fun j => ω ^ j.val)) := by
  obtain ⟨del,ha,hb⟩ := lags.confined layout mixed
  have letters := letters_rowBag _ (corrected_row (P := (A,B)) ha hb t)
  have split := lags.2.1 t ne
  rw [del.projected letters split (layout.short_primes split.packing)]
  rcases layout.short_forms split.packing with pure | more
  · have nil : imagesAt k 7 (R t) = 0 :=
      Multiset.card_eq_zero.mp ((image_count _ _ _).trans pure.2.2)
    have eight : number 5 (R t) = 8 := pure.2.1
    rw [nil,eight,(fromLags t ne).1 pure.2.2,full_alphabet prim,smul_zero,add_zero]
    exact (succ_nsmul' (cycleBag 5 1) 7)
  have ht : 0 < number 7 (R t) := by rw [number,more.2]; decide
  have one : number 5 (R t) = 1 := more.1
  rw [one,one_smul,(fromLags t ne).2 ht,(lags.four layout ht).2.1]

end Order19

end ConductorDescent.Statements
