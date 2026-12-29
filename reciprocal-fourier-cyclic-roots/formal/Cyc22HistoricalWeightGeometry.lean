module

public import Cyc22SquareValue
public import Cyc22SquareKeys
public import Cyc22SquareFullCounts
public import Cyc22HistoricalMinorReadback
import Cyc22SquareNullity
import Cyc22SquareIncidence
import Cyc22Shared93Claim

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

namespace HistoricalWeight

open Legendre.Kary.Signed.Laurent.FourierNewton
open Cyc22.Shared93 (label)
open Cyc22.GapTwo.LocalRoute (high shared fiber)
open Cyc22.Rect (capacity)
open Cyc22.Rect.Grading (fitsBoth fits_order)
open Cyc22.Rect.Grading.Regular (losses loss_iff losses_only on_width)
open Cyc22.LengthInterface (subFourier)

/-- ZMod 22 at this positive numeral has the original Fin 22 carrier.
The low bit is the actual parity; neither coordinate is negated. -/
private theorem crt (b : Bool) (t : ZMod 11) :
    c22ActualSiteAtCRT (if b then 1 else 0) t = label b t := by
  have h : ∀ (a : Bool) (x : ZMod 11),
      c22ActualSiteParity (label a x) = (if a then 1 else 0) ∧
      c22ActualSiteResidue (label a x) = x := by decide
  have e := site_key (label b t)
  rw [(h b t).1,(h b t).2] at e
  exact e

theorem same_layer (U : Shore) (b : Bool) :
    fiber U b = keys U (if b then 1 else 0) := by
  have read (V : Cyc22.Shared93.Orbit.Shore) (t : ZMod 11) :
      t ∈ fiber V b ↔ label b t ∈ V := by
    simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and]
  apply Finset.ext
  intro t
  have hh : t ∈ keys U (if b then 1 else 0) ↔ label b t ∈ U := by
    rw [mem_keys,crt]
    rfl
  rw [hh]
  exact read U t

theorem same_statistics (U : Shore) : high U = majority U ∧ shared U = doubles U := by
  have ht := key_total U
  have hu := key_sizes U
  have e0 : fiber U false = keys U 0 := same_layer U false
  have e1 : fiber U true = keys U 1 := same_layer U true
  unfold high shared
  erw [e0,e1,← key_majority U]
  change max (keys U 0).card (U.card-(keys U 0).card) =
      max (keys U 0).card (keys U 1).card ∧
    U.card-(keys U 0 ∪ keys U 1).card = doubles U
  exact ⟨congrArg (max (keys U 0).card) (by omega),by omega⟩

theorem same_capacity {p : Masks} (h : p.1.card ≤ p.2.card) :
    Fits p ↔ fitsBoth p := by
  rw [fits_order (p := p) h]
  unfold Fits capacity
  rw [(same_statistics p.1).1,(same_statistics p.1).2,
      (same_statistics p.2).1,(same_statistics p.2).2,
      Nat.add_comm (majority p.2) (doubles p.1)]
  rfl

/-- Equality of original ordered filters, before either cardinality or weight. -/
theorem same_filter (q : C22ProjectiveRoot) (s : ℕ) :
    positiveSites q s s = losses q.val s := by
  apply Finset.ext
  intro p
  erw [positiveSites,Finset.mem_filter,mem_shape,loss_iff,loss_sites,same_rank]
  constructor
  · rintro ⟨⟨a,b⟩,fit,pos⟩
    refine ⟨a,b,(same_capacity (p := p) (a.trans b.symm).le).mp fit,?_⟩
    rw [a] at pos
    exact Int.ofNat_lt.mp (sub_pos.mp pos)
  · rintro ⟨a,b,fit,lt⟩
    refine ⟨⟨a,b⟩,(same_capacity (p := p) (a.trans b.symm).le).mpr fit,?_⟩
    erw [a]
    exact sub_pos.mpr (Int.ofNat_lt.mpr lt)

end HistoricalWeight

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
