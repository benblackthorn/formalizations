module

public import ConductorDescent.Support.Nineteen.ProjectAll
public import ConductorDescent.Support.Nineteen.DigitCounts
import ConductorDescent.Support.Nineteen.UniformDigits
import ConductorDescent.Support.Nineteen.TwoPartitions
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Interval.NineteenShort
import ConductorDescent.Interval.NineteenRows
import ConductorDescent.Interval.Realization
import ConductorDescent.Interval.Test
import ConductorDescent.Support.Deletion

/-!
# The seven pentagons obtained from five heptagons
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

namespace Order19

open ConductorDescent.Interval
open Interval.Nineteen (Layout)

variable {k : ℕ} {A B : Row} {R : Lags} {X : Multiset ℂ} {L : List CycleData}

theorem Seven.deleted (del : Seven k) (split : Decomposes k X L) :
    deletedSevens k L = 7 • imagesAt k 7 L := by
  induction L generalizing X with
  | nil => simp [deletedSevens,imagesAt]
  | cons c L ih =>
    obtain ⟨_,_,hz,Y,rfl,tail⟩ := Decomposes.cons_iff.mp split
    by_cases e : c.1 = 7
    · have im : imagesAt k 7 (c :: L) = {deletePrimary k 7 c.2} + imagesAt k 7 L :=
        by simp [imagesAt,e]
      rw [im,smul_add,Multiset.nsmul_singleton,← ih tail]
      simp [deletedSevens,e,delete_cycle del.pos (by decide) del.seven
        (letter_ne_zero del.pos.ne' hz)]
    simpa [deletedSevens,imagesAt,e] using ih tail

theorem InverseLags.uniform (lags : InverseLags k A B R) (layout : Layout k A B)
    {t : Time} (ht : 0 < number 7 (R t)) : imagesAt k 7 (R t) = cycleBag 5 1 := by
  have mixed : UsesSeven R := ⟨t,ht⟩
  have prim := root_primitive 5 (by decide)
  obtain ⟨w,v,D,ea,eb,fromLags⟩ := lags.encodings layout mixed prim
  obtain ⟨del,ha,hb⟩ := lags.confined layout mixed
  have all : Fits w v D :=
    ((profile_counts_at_nineteen k layout.pair.odd layout.pair.least _ _ layout.pair.mem
      (layout.fst.split layout.pair.hk size_time) (layout.snd.split layout.pair.hk size_time)
      R lags mixed _ prim).2 w v D ea eb fromLags).2.2
  have ne := lags.ne ht
  have eq := uniform_profiles_at_nineteen.2 w v D
    (ea.content del ha prim layout.fst) (eb.content del hb prim layout.snd) all t ne
  rw [(lags.four layout ht).2.1,← (fromLags t ne).2 ht,eq,full_alphabet prim]

theorem InverseLags.eight (lags : InverseLags k A B R) (layout : Layout k A B)
    {t : Time} (ne : t ≠ 1) :
    SplitsIntoCycles 8 5
      (correctedList (deletePrimary k 7 ∘ A) (deletePrimary k 7 ∘ B) t) := by
  have split := lags.2.1 t ne
  rcases layout.short_forms split.packing with pure | more
  · rw [delete_corrected]
    apply delete_pentagons layout.pair.odd.pos (Pair_five layout.pair) (by decide) (by decide)
    exact split.packing.realize layout.pair.hk Nat.prime_five pure.1
      (by rw [Fintype.card_sum,Fintype.card_option,size_time])
  have ht : 0 < number 7 (R t) := by rw [number,more.2]; decide
  obtain ⟨del,ha,hb⟩ := lags.confined layout ⟨t,ht⟩
  have one : number 5 (R t) = 1 := more.1
  have letters := letters_rowBag _ (corrected_row (P := (A,B)) ha hb t)
  apply realize_cycles (by decide) (fun _ => 1) (fun _ => norm_one)
  rw [← delete_lag,del.projected letters split (layout.short_primes split.packing),
    one,one_smul,lags.uniform layout ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  exact (succ_nsmul' (cycleBag 5 1) 7).symm

end Order19

/-- The five heptagons become seven pentagons upon deletion. Deletion and
subsequent primary projection preserve all the required splittings, yielding
a normalized pair in the original fifth-primary alphabet. -/
theorem pentagon_projection_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    J A → J B → ∀ R, InverseLags k A B R →
      let δ := deletePrimary k 7
      let π := primaryProjection k 5
      (∀ t, 0 < number 7 (R t) → deletedSevens k (R t) = (7 : ℕ) • cycleBag 5 1) ∧
      AllPentagons (δ ∘ A) (δ ∘ B) ∧
      AllPentagons (π ∘ δ ∘ A) (π ∘ δ ∘ B) ∧
      0 < k.factorization 5 ∧
      (π ∘ δ ∘ A, π ∘ δ ∘ B) ∈ normalizedPairs (5 ^ k.factorization 5) Time := by
  intro k ho least A B pair a b R lags δ π
  have h : Interval.Nineteen.Pair k A B := ⟨ho,least,size_time,pair⟩
  have d := Pair_five h
  obtain ⟨layout⟩ := layout_of_rows h a b
  have p : Nat.Prime 7 := by decide
  have all : AllPentagons (δ ∘ A) (δ ∘ B) :=
    ⟨a.deleted ho.pos d p (by decide),b.deleted ho.pos d p (by decide),
      fun _ ht => lags.eight layout ht⟩
  have ha : IsRow k (δ ∘ A) := fun i => delete_root 7 (h.row i)
  have hb : IsRow k (δ ∘ B) := fun i => delete_root 7 (h.swap.row i)
  obtain ⟨pos,all',mem⟩ := all.primary ho.pos d ha hb
  refine ⟨?_,all,all',pos,mem⟩
  intro t ht
  have del : Seven k := ⟨ho.pos,d,lags.divides ht⟩
  rw [del.deleted (lags.2.1 t (lags.ne ht)),lags.uniform layout ht]

theorem pentagon_projection_at_nineteen_statement : PentagonProjectionAtNineteen :=
  pentagon_projection_at_nineteen

end ConductorDescent.Statements
