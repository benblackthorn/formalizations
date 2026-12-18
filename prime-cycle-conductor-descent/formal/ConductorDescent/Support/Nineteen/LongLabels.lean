module

public import ConductorDescent.Statements.NineteenEdges
public import ConductorDescent.Interval.NineteenAxis
public import ConductorDescent.Interval.NineteenDisplay
public import ConductorDescent.Interval.TimeLines
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Support.Nineteen.EraseCycles
import ConductorDescent.Interval.NineteenBands
import ConductorDescent.Support.Cycles.Lists
import ConductorDescent.Boundary.Splitting

/-!
# The twenty-four edges and the quotient of a long cycle
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

open Interval.Nineteen (Pair Major)
open ConductorDescent.Interval

variable {k q : ℕ} {A B : Row} {R : Lags} {t : Time} {c : CycleData}

theorem InverseLags.nonempty (lags : InverseLags k A B R) (mem : c ∈ R t) : t ≠ 1 := by
  rintro rfl
  simp [lags.1] at mem

namespace Display

/-- The two given enumerations, without any permutation of their positions. -/
@[expose]
noncomputable def physical (H : Display A B) (pair : Pair k A B) :
    Interval.Nineteen.Display k A B where
  pair := pair
  left := ⟨pair.hk,pair.row,H.c false,H.unit false,H.e false,H.entry false⟩
  right := ⟨pair.hk,pair.swap.row,H.c true,H.unit true,H.e true,H.entry true⟩

variable (H : Display A B) (pair : Pair k A B)

theorem ratio (e : Edge) : (H.physical pair).ratio e = label H e := by
  have val (b : Bool) (i : Fin 4) : (H.physical pair).colour b i = H.c b i ^ 5 := by
    cases b <;> rfl
  rw [label,Interval.Nineteen.Display.ratio,← val,← val,
    star_eq_inv pair.hk ((H.physical pair).legal _ _),div_eq_mul_inv]

theorem labels : (H.physical pair).support = insert 1 (edges.image (label H)) := by
  rw [Interval.Nineteen.Display.support,funext (H.ratio pair)]

theorem major (lags : InverseLags k A B R) (long : LongPrime R q) :
    Major (H.physical pair) q := by
  obtain ⟨large,t,ht⟩ := long
  exact ⟨large,t,_,(lags.2.1 t (lags.ne ht)).packing,List.count_pos_iff.mp ht⟩

theorem band (lags : InverseLags k A B R) (mem : c ∈ R t) (above : 5 < c.1) :
    Interval.Time.Band (H.physical pair).support c.1 (powerImage 5 (cycleBag c.1 c.2)) := by
  have split := lags.2.1 t (lags.nonempty mem)
  obtain ⟨pp,_,hz⟩ := split.1 c mem
  have miss : ¬ c.1 ∣ 5 := Nat.not_dvd_of_pos_of_lt (by decide) above
  exact Interval.Time.band pair.hk pp (pp.coprime_iff_not_dvd.mpr miss) hz
    (split.part mem) ((H.physical pair).supported t)

include H pair in
theorem long_labels (lags : InverseLags k A B R) (mem : c ∈ R t) (large : 11 ≤ c.1) :
    (∃ d ∈ R t, 5 < d.1 ∧ d.1 ≠ c.1) ∧
      (fun w : ℂ => w ^ 5) '' {w | w ∈ cycleBag c.1 c.2} = roots c.1 := by
  let h := H.physical pair
  have split := lags.2.1 t (lags.nonempty mem)
  have entry := List.mem_map_of_mem (f := Prod.fst) mem
  obtain ⟨p,hp,lo,ne⟩ := h.other_prime split.packing entry large
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
  refine ⟨⟨d,hd,by omega,ne⟩,?_⟩
  have block := H.band pair lags mem (by omega)
  obtain ⟨a,key⟩ := block.2.2
  have eq := h.base_band split.packing entry large block
  have zero : 1 ∈ powerImage 5 (cycleBag c.1 c.2) := by
    rw [eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,one_pow _⟩
  have unit : a = 1 := ((key 1).mp zero).symm.trans (one_pow _)
  ext z
  change (∃ w ∈ cycleBag c.1 c.2, w ^ 5 = z) ↔ z ^ c.1 = 1
  rw [← unit,← key]
  exact (Multiset.mem_toFinset.trans Multiset.mem_map).symm

end Display

end Order19

/-- At most 25 directed labels occur. A prime at least eleven requires another
prime above five at the same lag and uses its own subgroup in the quotient. -/
theorem long_cycle_labels_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ (H : Display A B) (R : Lags), InverseLags k A B R →
      (insert 1 (edges.image (label H))).card ≤ 25 ∧
      (∀ t, ∀ w ∈ rowBag (correctedList A B t), w ^ 5 ∈ insert 1 (edges.image (label H))) ∧
      ∀ t, ∀ c ∈ R t, 11 ≤ c.1 →
        (∃ d ∈ R t, 5 < d.1 ∧ d.1 ≠ c.1) ∧
        (fun w : ℂ => w ^ 5) '' {w | w ∈ cycleBag c.1 c.2} = roots c.1 := by
  intro k ho least A B mem H R lags
  have pair : Interval.Nineteen.Pair k A B := ⟨ho,least,size_time,mem⟩
  rw [← H.labels pair]
  refine ⟨(H.physical pair).short,(H.physical pair).supported,?_⟩
  exact fun _ _ hc hi => H.long_labels pair lags hc hi

theorem long_cycle_labels_at_nineteen_statement : LongCycleLabelsAtNineteen :=
  long_cycle_labels_at_nineteen

end ConductorDescent.Statements
