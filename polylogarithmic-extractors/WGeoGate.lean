module

public import OAITensorPrice
public import WGeoBase

import OAITensorPriceBasic
import OAITensorPriceWidth

/-! # The second phase of the Walsh crossing -/

public section
noncomputable section

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor

namespace WalshRank.Bridge

variable {A : Type} [AddCommGroup A] [Fintype A]

private theorem sum_walsh_pair (b : Walsh A) (r s : A) :
    (∑ l, ∑ k, (b.chi r k * b.chi s l) * b.chi k l) =
      (Fintype.card A : ℂ) * b.chi r s := by
  calc
    _ = ∑ l, b.chi s l * (∑ k, b.chi (r + l) k) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [b.add, b.symm l k]
      ring
    _ = _ := by
      simp [b.delta, b.add_eq_zero_iff, b.symm s r, mul_comm]

omit [AddCommGroup A] in
private theorem sum_triple_mul (f : A × A × A → ℂ) :
    (∑ t, triple A ℂ t * f t) = ∑ k, f (k, k, k) := by
  simp [Fintype.sum_prod_type, triple, ite_and, ite_mul]

omit [AddCommGroup A] in
private theorem sum_phase_mul (M : PhaseMat A) (f : Gate A → ℂ) :
    (∑ h, phase M h * f h) = ∑ i, ∑ j, M i j * f ((i, i), (j, j)) := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [phase, ite_mul]
  · intro i' _ hi
    simp [phase, Ne.symm hi]
  · simp

/-- The five local factors at the two turns, two output sites, and shared site. -/
private def turnFactors (b : Walsh A) (i j u v : A) (k l : A × A × A) : ℂ :=
  (b.chi i k.1 * b.chi k.2.1 v) * (b.chi j l.1 * b.chi l.2.1 u) *
    b.chi k.2.2 l.2.2

private theorem sum_turnFactors (b : Walsh A) (i j u v : A) :
    (∑ kl : (A × A × A) × (A × A × A),
      (triple A ℂ kl.1 * triple A ℂ kl.2) * turnFactors b i j u v kl.1 kl.2) =
      (Fintype.card A : ℂ) * b.chi (i + v) (j + u) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ k : A × A × A, triple A ℂ k *
          (∑ l : A × A × A, triple A ℂ l * turnFactors b i j u v k l) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ k, ∑ l, turnFactors b i j u v (k, k, k) (l, l, l) := by
      simp only [sum_triple_mul]
    _ = _ := by
      rw [Finset.sum_comm, ← sum_walsh_pair b (i + v) (j + u)]
      simp only [turnFactors, b.add, b.symm v, b.symm u]

private theorem sum_second_phase (b : Walsh A) (M : PhaseMat A)
    (x u y v : A) (w : Pair (Gate A)) :
    (∑ h : Gate A, phase M h *
      (wire (Gate A) ℂ w * (b.chi x h.1.1 * b.chi y h.2.1) *
        ((Fintype.card A : ℂ) * b.chi (h.1.2 + v) (h.2.2 + u)))) /
      (Fintype.card A : ℂ)^3 =
      b.chi u v * coeff b M (x + u) (y + v) * wire (Gate A) ℂ w := by
  have hcard : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_phase_mul]
  calc
    _ = ((Fintype.card A : ℂ) * b.chi u v * wire (Gate A) ℂ w *
        (∑ i, ∑ j, M i j * b.chi i j * b.chi (x + u) i * b.chi (y + v) j)) /
        (Fintype.card A : ℂ)^3 := by
      congr 1
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [b.add (x := x), b.add (x := y), b.add (x := i),
        b.chi_add_right, b.chi_add_right, b.symm i u, b.symm v j, b.symm v u]
      ring
    _ = _ := by
      unfold coeff
      field_simp

/-- Turn the matched phase inputs into the antipodal crossing using two shared triples. -/
theorem tp_second {A : Type} [AddCommGroup A] [Fintype A] (b : Walsh A)
    (M : PhaseMat A) (σ : Pair A) (p q d a c z : Plane) (P : ℝ)
    (hi : TP ((lines p a q c A).prod (Layout.wire d (-d) (Gate A)))
      (tmul (phase M) (wire (Gate A) ℂ)) P) :
    TP (tile p q d A) (crossed b (coeff b M) σ)
       (P + (perim3 a (-q) z + perim3 c (-p) z) * bits A) := by
  let L := tile p q d A
  let B := L.prod (lines p a q c A)
  let E := B.prod ((Layout.triple a (-q) z A).prod (Layout.triple c (-p) z A))
  let T (t : Tile A × Gate A) : ℂ :=
    phase M t.2 * (wire (Gate A) ℂ t.1.2 *
      (b.chi t.1.1.1.1 t.2.1.1 * b.chi t.1.1.2.1 t.2.2.1))
  have hreindex : B.Local ((lines p a q c A).prod (Layout.wire d (-d) (Gate A)))
      (fun t => (t.2, t.1.2)) := fun _ _ _ h => ⟨h.2, h.1.2⟩
  have hx : B.At p (fun t => b.chi t.1.1.1.1 t.2.1.1) :=
    fun _ _ h => congrArg₂ b.chi (h.1.1.1.1 rfl) (h.2.1.1 rfl)
  have hy : B.At q (fun t => b.chi t.1.1.2.1 t.2.2.1) :=
    fun _ _ h => congrArg₂ b.chi (h.1.1.2.1 rfl) (h.2.2.1 rfl)
  have hinput : TP B T P := by
    simpa only [T, add_zero, tmul_apply, mul_assoc] using
      (hi.pull hreindex).mul (hx.tp.mul hy.tp)

  have ha : E.At a (fun t => b.chi t.1.2.1.2 t.2.1.1) :=
    fun _ _ h => congrArg₂ b.chi (h.1.2.1.2 rfl) (h.2.1.1 rfl)
  have hnq : E.At (-q) (fun t => b.chi t.2.1.2.1 t.1.1.1.2.2) :=
    fun _ _ h => congrArg₂ b.chi (h.2.1.2.1 rfl) (h.1.1.1.2.2 rfl)
  have hc : E.At c (fun t => b.chi t.1.2.2.2 t.2.2.1) :=
    fun _ _ h => congrArg₂ b.chi (h.1.2.2.2 rfl) (h.2.2.1 rfl)
  have hnp : E.At (-p) (fun t => b.chi t.2.2.2.1 t.1.1.1.1.2) :=
    fun _ _ h => congrArg₂ b.chi (h.2.2.2.1 rfl) (h.1.1.1.1.2 rfl)
  have hz : E.At z (fun t => b.chi t.2.1.2.2 t.2.2.2.2) :=
    fun _ _ h => congrArg₂ b.chi (h.2.1.2.2 rfl) (h.2.2.2.2 rfl)
  have hturn : TP E (fun t => turnFactors b t.1.2.1.2 t.1.2.2.2
      t.1.1.1.1.2 t.1.1.1.2.2 t.2.1 t.2.2) 0 := by
    simpa only [turnFactors, add_zero] using
      ((ha.tp.mul hnq.tp).mul (hc.tp.mul hnp.tp)).mul hz.tp

  have hshared := (tp_triple a (-q) z A).tmul (tp_triple c (-p) z A)
  have hnetwork := (hinput.tmul hshared).mul hturn
  simp only [add_zero, ← add_mul] at hnetwork
  have hclosed : TP B (fun t => T t * ((Fintype.card A : ℂ) *
      b.chi (t.2.1.2 + t.1.1.2.2) (t.2.2.2 + t.1.1.1.2)))
      (P + (perim3 a (-q) z + perim3 c (-p) z) * bits A) := by
    refine hnetwork.contract.congr fun t => ?_
    simp only [tmul_apply]
    rw [← sum_turnFactors, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

  have hnormalized : TP L (fun t => b.chi t.1.1.2 t.1.2.2 *
      coeff b M (t.1.1.1 + t.1.1.2) (t.1.2.1 + t.1.2.2) * wire (Gate A) ℂ t.2)
      (P + (perim3 a (-q) z + perim3 c (-p) z) * bits A) := by
    refine (hclosed.contract.smul (((Fintype.card A : ℂ)^3)⁻¹)).congr ?_
    rintro ⟨⟨⟨x, u⟩, ⟨y, v⟩⟩, w⟩
    simpa only [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, T, mul_assoc] using
      sum_second_phase b M x u y v w

  have hσx : L.At p (fun t => b.chi t.1.1.1 σ.1) :=
    fun _ _ h => congrArg (fun x => b.chi x σ.1) (h.1.1.1 rfl)
  have hσu : L.At (-p) (fun t => b.chi t.1.1.2 σ.1) :=
    fun _ _ h => congrArg (fun u => b.chi u σ.1) (h.1.1.2 rfl)
  have hσy : L.At q (fun t => b.chi t.1.2.1 σ.2) :=
    fun _ _ h => congrArg (fun y => b.chi y σ.2) (h.1.2.1 rfl)
  have hσv : L.At (-q) (fun t => b.chi t.1.2.2 σ.2) :=
    fun _ _ h => congrArg (fun v => b.chi v σ.2) (h.1.2.2 rfl)
  have hout := hnormalized.mul ((hσx.tp.mul hσu.tp).mul (hσy.tp.mul hσv.tp))
  simp only [add_zero] at hout
  refine hout.congr fun t => ?_
  simp only [crossed, cross, tmul_apply, b.add]
  ring

end WalshRank.Bridge
