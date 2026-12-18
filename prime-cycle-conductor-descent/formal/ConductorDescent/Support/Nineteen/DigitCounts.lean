module

public import ConductorDescent.Support.Nineteen.LiftPhases
import ConductorDescent.Support.Nineteen.TwoPartitions
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Interval.NineteenWords
import ConductorDescent.Interval.Test

/-!
# Counting in any primitive fifth root
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

open Interval.Nineteen (Layout Pentagons corrected_digit completed_digit)
open ConductorDescent.Interval

variable {k : ℕ} {ω : ℂ} {A B : Row} {R : Lags} {w v : Word} {D : Profiles}

theorem Encodes.seventh (enc : Encodes k ω A w) (del : Seven k) (ha : IsRow 35 A)
    (x : Time) : A x ^ 7 = (ω ^ 7) ^ (w x).val := by
  rw [← del.seventh (ha x),enc x,pow_right_comm]

theorem Encodes.content (enc : Encodes k ω A w) (del : Seven k) (ha : IsRow 35 A)
    (prim : IsPrimitiveRoot ω 5) (pack : Pentagons k A) : Content w := by
  have root := prim.pow_of_coprime 7 (by decide)
  intro d
  have hd : ((ω ^ 7) ^ d.val) ^ 5 = 1 := by rw [pow_right_comm,root.pow_eq_one,one_pow]
  exact (completed_digit root (enc.seventh del ha) d).symm.trans
    (pack.power_counts del.pos size_time ha hd)

theorem FromLags.bins (fromLags : FromLags k R ω D) (lags : InverseLags k A B R)
    (layout : Layout k A B) (mixed : UsesSeven R) (prim : IsPrimitiveRoot ω 5)
    (a : Encodes k ω A w) (b : Encodes k ω B v) {t : Time} (ne : t ≠ 1) (j : Digit) :
    N w v t j + (if j = 0 then 2 else 0) =
      1 + 7 * ((D t).count j + if j = 0 then 1 else 0) := by
  obtain ⟨del,ha,hb⟩ := lags.confined layout mixed
  have letters := letters_rowBag _ (corrected_row (P := (A,B)) ha hb t)
  have root := prim.pow_of_coprime 7 (by decide)
  have p : ω ^ j.val ∈ roots 5 := letter_pow prim.pow_eq_one
  have inj : Function.Injective (fun d : Digit => ω ^ d.val) :=
    fun i l e => Fin.ext (prim.pow_inj i.isLt l.isLt e)
  have eq : ω ^ j.val = 1 ↔ j = 0 :=
    ⟨fun e => inj (show ω ^ j.val = ω ^ (0 : Digit).val from e.trans (pow_zero ω).symm),
      fun e => by rw [e,Fin.val_zero,pow_zero]⟩
  have count := (corrected_digit root (a.seventh del ha) (b.seventh del hb) t j).symm
  rw [pow_right_comm ω 7 j.val,del.power letters p,
    fromLags.corrected lags layout mixed prim ne,Multiset.count_add,count_fifth p,
    Multiset.count_nsmul,Multiset.count_cons,Multiset.count_map_eq_count' _ _ inj j,
    if_congr eq rfl rfl] at count
  exact count

end Order19

/-- For any choice of primitive root the projected rows and projected heptagons
give the actual multiplicities of (24.3). -/
theorem profile_counts_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    J A → J B → ∀ R, InverseLags k A B R → UsesSeven R →
    ∀ ω : ℂ, IsPrimitiveRoot ω 5 →
      (∃ w v D, Encodes k ω A w ∧ Encodes k ω B v ∧ FromLags k R ω D) ∧
      ∀ w v D, Encodes k ω A w → Encodes k ω B v → FromLags k R ω D →
        Content w ∧ Content v ∧ Fits w v D := by
  intro k ho least A B pair a b R lags mixed ω prim
  have h : Interval.Nineteen.Pair k A B := ⟨ho,least,size_time,pair⟩
  obtain ⟨layout⟩ := layout_of_rows h a b
  obtain ⟨del,ha,hb⟩ := lags.confined layout mixed
  refine ⟨lags.encodings layout mixed prim,?_⟩
  intro w v D ea eb fromLags
  refine ⟨ea.content del ha prim layout.fst,eb.content del hb prim layout.snd,?_⟩
  intro t ne
  obtain ⟨size,nz⟩ := fromLags.support lags layout ne
  have eq := fromLags.bins lags layout mixed prim ea eb ne
  refine ⟨size,nz,?_,?_⟩
  · have e := eq 0
    simp only [Multiset.count_eq_zero_of_notMem nz,ite_true] at e
    omega
  intro j hj
  simpa [hj] using eq j

theorem profile_counts_at_nineteen_statement : ProfileCountsAtNineteen :=
  profile_counts_at_nineteen

end ConductorDescent.Statements
