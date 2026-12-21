module
public import WGeoLayout

import OAITensorLayoutBasic
import OAITensorPriceBasic
import WGeoLines

/-! # Passing the auxiliary wires along the diagonals of the grid -/

public section
noncomputable section
open Classical OAI.NumberTheory.Transcendence.Tensor

namespace WalshRank.Bridge.Grid

variable {A X J : Type} {r : ℕ}

private theorem step_p (p q : Plane) (i j : ℕ) :
    hub p q r (i+1) j + shrink r p = hub p q r i j - shrink r p := by
  simp only [hub, shrink, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  module

private theorem step_q (p q : Plane) (i j : ℕ) :
    hub p q r i (j+1) + shrink r q = hub p q r i j - shrink r q := by
  simp only [hub, shrink, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  module

private theorem incoming_p (p q : Plane) (c : Cell r) :
    (front p q A r).At (loc p q c + shrink r p)
      (fun z => (enter z.1 z.2 c).1) := by
  intro x y he
  simp only [enter]
  by_cases h : 0 < c.1.val
  · simp only [h, ↓reduceDIte]
    apply (he.2 (⟨c.1.val-1, by omega⟩,c.2)).1
    change hub p q r c.1.val c.2.val + _ = hub p q r (c.1.val-1) c.2.val - _
    simpa only [Nat.sub_add_cancel h] using step_p (r:=r) p q (c.1.val-1) c.2.val
  · simp only [h, ↓reduceDIte]
    apply (he.1 c.2).1
    simp [loc, xp, Nat.eq_zero_of_not_pos h]

private theorem incoming_q (p q : Plane) (c : Cell r) :
    (front p q A r).At (loc p q c + shrink r q)
      (fun z => (enter z.1 z.2 c).2) := by
  intro x y he
  simp only [enter]
  by_cases h : 0 < c.2.val
  · simp only [h, ↓reduceDIte]
    apply (he.2 (c.1,⟨c.2.val-1, by omega⟩)).2
    change hub p q r c.1.val c.2.val + _ = hub p q r c.1.val (c.2.val-1) - _
    simpa only [Nat.sub_add_cancel h] using step_q (r:=r) p q c.1.val (c.2.val-1)
  · simp only [h, ↓reduceDIte]
    apply (he.1 c.1).2
    simp [loc, yp, Nat.eq_zero_of_not_pos h]

private theorem one_crossing [Finite A] (p q d : Plane) (c : Cell r) (f : Gate A → ℂ)
    {w : ℝ} (h : TP (tile p q d A) (tmul f (wire (Gate A) ℂ)) w) :
    TP ((front p q A r).prod (Layout.wire
      (loc p q c + shrink r d) (loc p q c - shrink r d) (Gate A)))
      (tmul (fun z => f (atCell z.1 z.2 c)) (wire (Gate A) ℂ)) ((r:ℝ)⁻¹ * w) := by
  let k (z : Plane) := loc p q c + shrink r z
  have hl (z v : Plane) : dist (k z) (k v) ≤ (r:ℝ)⁻¹ * dist z v := by
    simp [k, shrink, dist_smul₀]
  have H := h.map k (by positivity) hl
  simp only [tile, lines, Layout.wire, Layout.map_prod, Layout.map_atom,
    k, shrink, smul_neg, ← sub_eq_add_neg] at H
  have hloc : (front p q A r).Local
      (lines (loc p q c + shrink r p) (loc p q c - shrink r p)
        (loc p q c + shrink r q) (loc p q c - shrink r q) A)
      (fun z => atCell z.1 z.2 c) := by
    refine ((incoming_p p q c).local_atom.prod ?_).prod
      ((incoming_q p q c).local_atom.prod ?_)
    · exact fun _ _ _ e hs => (e.2 c).1 hs
    · exact fun _ _ _ e hs => (e.2 c).2 hs
  exact H.pull ((hloc.comp ((front p q A r).local_fst _)).prod
    ((front p q A r).local_snd _))

private def Relay (L : Layout Plane X) (J : Type) (F : X → ℂ)
    (a b : Plane) (p : ℝ) : Prop :=
  TP (L.prod (Layout.wire a b J)) (tmul F (wire J ℂ)) p

variable [Finite X] [Fintype J] {L : Layout Plane X}

private theorem join_relay {F G : X → ℂ} {a b c : Plane} {p q : ℝ}
    (f : Relay L J F a b p) (g : Relay L J G b c q) :
    Relay L J (fun x => F x * G x) a c (p + q) := by
  let K := L.prod (Layout.wire a c J)
  let M := K.prod (Layout.atom b J)
  have hl : M.Local (L.prod (Layout.wire a b J)) (fun z => (z.1.1,z.1.2.1,z.2)) :=
    fun _ _ _ h => ⟨h.1.1, h.1.2.1, h.2⟩
  have hr : M.Local (L.prod (Layout.wire b c J)) (fun z => (z.1.1,z.2,z.1.2.2)) :=
    fun _ _ _ h => ⟨h.1.1, h.2, h.1.2.2⟩
  refine ((TP.mul (TP.pull f hl) (TP.pull g hr)).contract).congr ?_
  rintro ⟨x,i,k⟩
  simp [tmul, wire, mul_ite, ite_mul]

private theorem trivial_relay (L : Layout Plane X) (J : Type) [Finite J] (a b : Plane) :
    Relay L J (fun _ => 1) a b (dist a b * bits J) := by
  simpa only [Relay, zero_add] using (TP.const L (1 : ℂ)).tmul (tp_wire a b J)

private theorem relay_chain (z : ℕ → Plane) {n : ℕ} (F : Fin n → X → ℂ)
    (p : Fin n → ℝ) (h : ∀ i, Relay L J (F i) (z i.val) (z (i.val+1)) (p i)) :
    Relay L J (fun x => ∏ i, F i x) (z 0) (z n) (∑ i, p i) := by
  induction n with
  | zero =>
    simpa using trivial_relay L J (z 0) (z 0)
  | succ n ih =>
    have ht := ih (fun i => F i.castSucc) (fun i => p i.castSucc) fun i => h i.castSucc
    simpa only [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Fin.val_last] using
      join_relay ht (h (Fin.last n))

private def pathPoint (p q d : Plane) (l : Line r) (i : ℕ) :=
  dp p q d l - (2*i/(r:ℝ)) • d

private theorem line_step (p q d : Plane) (hd : p+q=d) (l : Line r) (i : Fin (spanLen l)) :
    pathPoint p q d l i.val = loc p q (cellOn l i) + shrink r d ∧
    pathPoint p q d l (i.val+1) = loc p q (cellOn l i) - shrink r d := by
  subst d
  cases hl : l.1 <;>
    simp only [pathPoint, dp, hl, loc, cellOn, Bool.false_eq_true, ↓reduceIte, hub, shrink,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero, div_eq_mul_inv] <;>
    constructor <;> module

variable [Fintype A]

private theorem line_cost (p q d D : Plane) (hd : p+q=d) (l : Line r)
    (f : Cell r → Gate A → ℂ) (w : Cell r → ℝ)
    (h : ∀ c, TP (tile p q d A) (tmul (f c) (wire (Gate A) ℂ)) (w c)) :
    Relay (front p q A r) (Gate A)
      (fun z => ∏ i, f (cellOn l i) (atCell z.1 z.2 (cellOn l i))) D (-D)
      (∑ i, ((r:ℝ)⁻¹ * w (cellOn l i)) +
        (dist D (dp p q d l) + dist (-D) (dm p q d l)) * bits (Gate A)) := by
  let F (i : Fin (spanLen l)) (z : Entry A r × Path A r) :=
    f (cellOn l i) (atCell z.1 z.2 (cellOn l i))
  have ht := relay_chain (J:=Gate A) (L:=front p q A r) (pathPoint p q d l) F
    (fun i => (r:ℝ)⁻¹ * w (cellOn l i)) fun i => by
      rw [(line_step p q d hd l i).1, (line_step p q d hd l i).2]
      exact one_crossing p q d _ _ (h _)
  have haft := join_relay ht (trivial_relay (front p q A r) (Gate A)
    (pathPoint p q d l (spanLen l)) (-D))
  have hb := join_relay (trivial_relay (front p q A r) (Gate A) D (pathPoint p q d l 0)) haft
  have h0 : pathPoint p q d l 0 = dp p q d l := by simp [pathPoint]
  have he : pathPoint p q d l (spanLen l) = dm p q d l := rfl
  rw [h0,he,dist_comm (dm p q d l)] at hb
  simp only [one_mul, mul_one] at hb
  convert hb using 1
  ring

/-- The two signal families use the rows and columns. The auxiliary wires use
the diagonals. The empty line accounts for the difference between 2r−1 and 2r. -/
theorem routed [Nonempty A] (p q d D : Plane) (hd : p+q=d)
    (f : Cell r → Gate A → ℂ) (w : Cell r → ℝ)
    (h : ∀ c, TP (tile p q d A) (tmul (f c) (wire (Gate A) ℂ)) (w c)) :
    TP ((front p q A r).prod (bundle D A r)) (tmul (assemble f) (straight A r))
      ((r:ℝ)⁻¹ * ∑ c, w c + 4 * ropeCost p q d D r * bits A) := by
  let M := (front p q A r).prod (bundle D A r)
  have hl (l : Line r) :
      M.Local ((front p q A r).prod (Layout.wire D (-D) (Gate A))) (fun z => (z.1,z.2 l)) :=
    fun _ _ _ he => ⟨he.1,he.2 l⟩
  have H := TP.prod (s:=Finset.univ)
    (fun l _ => TP.pull (line_cost p q d D hd l f w h) (hl l))
  refine (TP.congr H ?_).mono ?_
  · rintro ⟨z,v⟩
    simp only [tmul, Finset.prod_mul_distrib, assemble, straight]
    rw [prod_lines (r:=r) (fun c => f c (atCell z.1 z.2 c))]
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_lines,
      Gate, Pair, bits_prod, ropeCost]
    exact le_of_eq (by ring)

end WalshRank.Bridge.Grid
