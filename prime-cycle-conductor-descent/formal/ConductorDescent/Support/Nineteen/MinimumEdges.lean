module

public import ConductorDescent.Support.Nineteen.LongLabels
public import ConductorDescent.Interval.NineteenDuplicates
import ConductorDescent.Interval.NineteenSolitary
import ConductorDescent.Interval.NineteenAxis
import ConductorDescent.Support.Cycles.Lists

/-!
# Counting the isolated inverse classes
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

open ConductorDescent.Interval.Nineteen (Pair Major Solitary)
open Finset

variable {k q : ℕ} {A B : Row} {R : Lags}

theorem Display.one_edge (H : Display A B) (pair : Pair k A B)
    (lags : InverseLags k A B R) (long : LongPrime R q)
    {e : Edge} (only : Solitary (H.physical pair) q e) : Single H R q e := by
  let D := H.physical pair
  obtain ⟨ne,valid,pow⟩ := Interval.Nineteen.in_ordinary.mp only.clean.1
  rw [Single,← H.ratio pair]
  refine ⟨only.legal,ne,pow,?_,?_⟩
  · intro f hf eq
    rw [← H.ratio pair] at eq
    exact only.alone f hf eq
  intro t c hc above diff w hw
  have split := (lags.2.1 t (lags.nonempty hc)).packing
  have block := H.band pair lags hc above
  have mem := List.mem_map_of_mem (f := Prod.fst) hc
  have miss : ¬ c.1 ∣ 5 := Nat.not_dvd_of_pos_of_lt (by decide) above
  have big := H.major pair lags long
  have hit : w ^ 5 ∈ powerImage 5 (cycleBag c.1 c.2) :=
    Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨w,hw,rfl⟩)
  rw [star_eq_inv pair.hk (D.valid valid)]
  constructor
  · intro eq
    exact diff ((only.clean.unique big split mem miss block).mp (eq ▸ hit))
  intro eq
  exact diff ((only.clean.inverse.unique big split mem miss block).mp (eq ▸ hit))

theorem Display.minimum (H : Display A B) (pair : Pair k A B)
    (lags : InverseLags k A B R) (long : LongPrime R q) :
    3 ≤ (singleClasses H R q).card := by
  by_contra! few
  let D := H.physical pair
  let C := singleClasses H R q
  let S := edges.filter (fun e => Solitary D q e)
  have sub : S.image D.ratio ⊆ C.biUnion id := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    have h := H.one_edge pair lags long (mem_filter.mp he).2
    rw [show D.ratio e = label H e from H.ratio pair e]
    exact mem_biUnion.mpr ⟨{label H e,star (label H e)},
      mem_image.mpr ⟨e,mem_filter.mpr ⟨h.1,h⟩,rfl⟩,mem_insert_self _ _⟩
  have inj : Set.InjOn D.ratio S := by
    intro e he f hf eq
    exact (mem_filter.mp hf).2.alone e (mem_filter.mp he).1 eq
  have each (T) (ht : T ∈ C) : (id T).card ≤ 2 := by
    obtain ⟨e,_,rfl⟩ := mem_image.mp ht
    exact (card_insert_le _ _).trans_eq (by rw [card_singleton])
  have cap : S.card ≤ 4 := by
    rw [← card_image_of_injOn inj]
    refine (card_le_card sub).trans (card_biUnion_le.trans
      ((sum_le_sum each).trans ?_))
    rw [sum_const,nsmul_eq_mul]
    change C.card < 3 at few
    simpa only [Nat.cast_id] using Nat.mul_le_mul_right 2 (show C.card ≤ 2 by omega)
  have big := H.major pair lags long
  have := (big.crowded cap).trans big.edge_cap
  omega

end Order19

end ConductorDescent.Statements
