module

public import Order25ActorBridge
public import Order25LinesStationary
public import Order25RowOffsets
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Compute the fixed count from the cokernel of P − I on the phase quotient. -/

public section
noncomputable section
namespace Order25.RowIncidence.Geometry.CountAct

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open Module Offsets
open LegendrePairs.Order25.Lines.Orbit
  (Gamma clock Stable mass project pack moveRaw configEquiv fixed_raw mass_fixed)

private def unwrap (d : F → W) (k s : F) : F := (d k).val s

private theorem wrap_back (d : F → W) : pack (unwrap d) = d := by
  funext k
  apply Subtype.ext
  funext s
  change (d k).val s - (d k).val 0 = (d k).val s
  rw [(d k).property,sub_zero]

/-- Re-anchor at the physical row zero after the actual actor, even if g moves zero. -/
def fixedOperator (g : Gamma) : (F → W) →ₗ[F] (F → W) where
  toFun d k := ⟨fun s => (d (clock g k)).val (g.1 s) -
    (d (clock g k)).val (g.1 0), sub_self _⟩
  map_add' a b := by
    funext k
    apply Subtype.ext
    funext s
    change ((a (clock g k)).val (g.1 s)+(b (clock g k)).val (g.1 s)) -
      ((a (clock g k)).val (g.1 0)+(b (clock g k)).val (g.1 0)) = _
    change _ = ((a (clock g k)).val (g.1 s)-(a (clock g k)).val (g.1 0)) +
      ((b (clock g k)).val (g.1 s)-(b (clock g k)).val (g.1 0))
    ring
  map_smul' a d := by
    funext k
    apply Subtype.ext
    funext s
    change a*(d (clock g k)).val (g.1 s)-a*(d (clock g k)).val (g.1 0) =
      a*((d (clock g k)).val (g.1 s)-(d (clock g k)).val (g.1 0))
    ring

theorem fixedOperator_read (g : Gamma) (d : F → W) (k s : F) :
    (fixedOperator g d k).val s =
      (d (clock g k)).val (g.1 s)-(d (clock g k)).val (g.1 0) := by rfl

private theorem move_unpack (g : Gamma) (d : F → W) :
    pack (moveRaw g (unwrap d)) = fixedOperator g d := rfl

/-- Gauge preservation follows on the actual quotient: stable actors fix its zero,
and each gauge input is another representative of exactly that zero. -/
theorem fixedOperator_gauge {g : Gamma} {L : Labels} (hg : Stable g L)
    (d : F → W) (hd : d ∈ Gauge L) : fixedOperator g d ∈ Gauge L := by
  have hz : project (read L) (unwrap 0) = 0 := by
    change (Gauge L).mkQ (pack (unwrap 0)) = 0
    rw [wrap_back,map_zero]
  have hz' : project (read L) (moveRaw g (unwrap 0)) = 0 := hz
  have hit :
      _root_.LegendrePairs.Order25.Lines.Orbit.act g (configEquiv ⟨L,0⟩) = configEquiv ⟨L,0⟩ :=
    (fixed_raw g L 0 (unwrap 0) hz).mpr ⟨hg,hz'⟩
  have hx : project (read L) (unwrap d) = 0 := by
    change (Gauge L).mkQ (pack (unwrap d)) = 0
    rw [wrap_back, Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hd
  have hm := ((fixed_raw g L 0 (unwrap d) hx).mp hit).2
  change (Gauge L).mkQ (pack (moveRaw g (unwrap d))) = 0 at hm
  rw [move_unpack, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hm
  exact hm

/-- The physical stable action on phase pages, with the original k,s pullback. -/
def fixedDescend (g : Gamma) (L : Labels) (h : Stable g L) : Space L →ₗ[F] Space L :=
  descend L (fixedOperator g) (fixedOperator_gauge h)

/-- Evaluation at an original offset, without exposing the quotient eliminator. -/
theorem fixedDescend_pack (g : Gamma) (L : Labels) (hg : Stable g L)
    (X : LegendrePairs.Order25.Lines.Orbit.Raw) :
    fixedDescend g L hg ((Gauge L).mkQ (pack X)) =
      (Gauge L).mkQ (pack (moveRaw g X)) := by
  unfold fixedDescend
  rw [descend_mk, LegendrePairs.Order25.Lines.Orbit.op_pack g
    (fixedOperator g) (fixedOperator_read g) X]

private theorem fixed_ker (L : Labels) (T : Space L →ₗ[F] Space L) :
    fixed L T = LinearMap.ker (T - LinearMap.id) := by
  ext x
  change T x = x ↔ ((T - LinearMap.id : Space L →ₗ[F] Space L) x) = 0
  simp only [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- Fixed-fibre mass is the exact linear cokernel power, without a numerical rank premise. -/
theorem mass_cokernel (g : Gamma) (L : Labels) (h : Stable g L) :
    mass g L = 5 ^ finrank F
      (Space L ⧸ LinearMap.range (fixedDescend g L h - LinearMap.id)) := by
  let T := fixedDescend g L h
  have hm := mass_fixed g L (fixedOperator g) (fixedOperator_gauge h) (fixedOperator_read g)
  change mass g L = Nat.card ↥(fixed L T) at hm
  rw [hm, weight _, fixed_ker]
  apply congrArg (fun n : ℕ => 5^n)
  have hk := LinearMap.finrank_range_add_finrank_ker (T - LinearMap.id)
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (T - LinearMap.id))
  rw [Nat.add_comm] at hk
  exact Nat.add_right_cancel (hk.trans hq.symm)

end Order25.RowIncidence.Geometry.CountAct
end
