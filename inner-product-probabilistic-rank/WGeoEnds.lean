module

public import WGeoLayout

import OAITensorLayoutBasic
import OAITensorPriceBasic

/-! # Transfer from grid endpoints to the frame -/

public section

open Classical OAI.NumberTheory.Transcendence.Tensor
namespace WalshRank.Bridge.Grid

variable {A : Type} {r : ℕ}

private theorem tp_readWire {X : Type} [Finite A] {L : Layout Plane X}
    {s t : Plane} {u v : X → A} (hu : L.At s u) (hv : L.At t v) :
    TP L (fun x => wire A ℂ (u x, v x)) (dist s t * bits A) :=
  (tp_wire s t A).pull (hu.local_atom.prod hv.local_atom)

private noncomputable def endCheck [NeZero r]
    (z : Ends A r) (x : Entry A r) (w : Path A r) (i : Fin r) : ℂ :=
  (wire A ℂ ((start z i).1, (x i).1) * wire A ℂ ((finish z i).1, (leave w i).1)) *
  (wire A ℂ ((start z i).2, (x i).2) * wire A ℂ ((finish z i).2, (leave w i).2))

private theorem tp_endChecks [Fintype A] [NeZero r] (p q P Q D : Plane) :
    TP ((frame P Q D A r).prod (front p q A r))
      (fun u => ∏ i, endCheck u.1.1 u.2.1 u.2.2 i) (endsCost p q P Q r * bits A) := by
  let L := (frame P Q D A r).prod (front p q A r)
  have hstartP (i : Fin r) : L.At P (fun u => (start u.1.1 i).1) :=
    fun _ _ e => (e.1.1 i).1.1 rfl
  have hfinishP (i : Fin r) : L.At (-P) (fun u => (finish u.1.1 i).1) :=
    fun _ _ e => (e.1.1 i).1.2 rfl
  have hstartQ (i : Fin r) : L.At Q (fun u => (start u.1.1 i).2) :=
    fun _ _ e => (e.1.1 i).2.1 rfl
  have hfinishQ (i : Fin r) : L.At (-Q) (fun u => (finish u.1.1 i).2) :=
    fun _ _ e => (e.1.1 i).2.2 rfl
  have hx (i : Fin r) : L.At (xp p q i) (fun u => (u.2.1 i).1) :=
    fun _ _ e => (e.2.1 i).1 rfl
  have hy (i : Fin r) : L.At (yp p q i) (fun u => (u.2.1 i).2) :=
    fun _ _ e => (e.2.1 i).2 rfl
  have hleaveP (i : Fin r) : L.At (xm p q i) (fun u => (leave u.2.2 i).1) :=
    fun _ _ e => (e.2.2 (last r, i)).1 rfl
  have hleaveQ (i : Fin r) : L.At (ym p q i) (fun u => (leave u.2.2 i).2) :=
    fun _ _ e => (e.2.2 (i, last r)).2 rfl
  have hc (i : Fin r) :=
    ((tp_readWire (hstartP i) (hx i)).mul (tp_readWire (hfinishP i) (hleaveP i))).mul
      ((tp_readWire (hstartQ i) (hy i)).mul (tp_readWire (hfinishQ i) (hleaveQ i)))
  simpa only [endCheck, endsCost, Finset.sum_mul, add_mul] using
    (TP.prod (s := Finset.univ) (fun i _ => hc i))

private theorem endCheck_eq [NeZero r] (z : Ends A r) (x : Entry A r) (w : Path A r)
    (i : Fin r) :
    endCheck z x w i = if x i = start z i ∧ leave w i = finish z i then 1 else 0 := by
  simp only [endCheck, wire, boole_mul, ← ite_and, Prod.ext_iff, and_and_and_comm, eq_comm]

private theorem contract_endChecks [Fintype A] [NeZero r]
    (f : Cell r → Gate A → ℂ) (z : Board A r) :
    (∑ u : Entry A r × Path A r,
      (∏ i, endCheck z.1 u.1 u.2 i) * tmul (assemble f) (straight A r) (u, z.2)) =
    score f z.1 * straight A r z.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [endCheck_eq, Fintype.prod_boole, forall_and, ← funext_iff, tmul_apply]
  simp_rw [ite_mul, zero_mul, one_mul, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [score, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : leave w = finish z.1 <;> simp [hw, assemble]

private theorem tp_adjust [AddCommGroup A] [Fintype A]
    (b : Walsh A) (P Q D : Plane) :
    TP (frame P Q D A r) (fun z => adjust b z.1) (dist P Q * bits A) := by
  let L := frame P Q D A r
  let y : Board A r → A := fun z => ∑ i, (z.1 i).2.1
  have hx : L.At P (fun z => ∑ i, (z.1 i).1.1) := by
    intro u v e
    exact Finset.sum_congr rfl (fun i _ => (e.1 i).1.1 rfl)
  have hy : L.At Q y := by
    intro u v e
    exact Finset.sum_congr rfl (fun i _ => (e.1 i).2.1 rfl)
  have hchi : (L.prod (Layout.atom Q A)).At Q
      (fun u => b.chi u.2 (y u.1)) := by
    intro u v e
    exact congrArg₂ b.chi (e.2 rfl) (hy _ _ e.1)
  simpa only [adjust, add_zero] using (hx.band_send Q).sub hchi.tp

theorem tp_ends {A : Type} [AddCommGroup A] [Fintype A] {r : ℕ} [NeZero r]
    (b : Walsh A) (f : Cell r → Gate A → ℂ) (p q P Q D : Plane) (a : ℝ)
    (h : TP ((front p q A r).prod (bundle D A r)) (tmul (assemble f) (straight A r)) a) :
    TP (frame P Q D A r) (run b f)
      (a + (endsCost p q P Q r + dist P Q) * bits A) := by
  have hlocal : ((frame P Q D A r).prod (front p q A r)).Local
      ((front p q A r).prod (bundle D A r)) (fun u => (u.2, u.1.2)) :=
    fun _ _ _ e => ⟨e.2, e.1.2⟩
  have hscore := ((tp_endChecks p q P Q D).mul (h.pull hlocal)).contract.congr
    (contract_endChecks f)
  rw [show a + (endsCost p q P Q r + dist P Q) * bits A =
    dist P Q * bits A + (endsCost p q P Q r * bits A + a) by ring]
  exact ((tp_adjust b P Q D).mul hscore).congr (fun z => (mul_assoc _ _ _).symm)

end WalshRank.Bridge.Grid
