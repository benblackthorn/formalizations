module

public import OAITensorPrice
public import WGeoBase

import OAITensorLayoutBasic
import OAITensorPriceBasic
import OAITensorPriceWidth
import WGeoCopy

/-! # Moving the corner labels and extending the wires before applying the characters -/

public section

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

namespace WalshRank.Bridge

private theorem tpCopyAt {S X I : Type} [PseudoMetricSpace S] [Finite X]
    [Fintype I] [Nonempty I] [DecidableEq I]
    {L : Layout S X} {T : X → ℂ} {P : ℝ} {a b c : S}
    {i j v u g : X → I}
    (hi : L.At a i) (hj : L.At b j) (hv : L.At a v) (hu : L.At b u)
    (hg : L.At c g) (he : ∀ x, T x ≠ 0 → i x = j x) (ht : TP L T P) :
    TP L (fun x => T x * (if v x = u x ∧ g x = i x then 1 else 0))
      (P + perim3 a b c * bits I) := by
  have hw : Width {a,b,c,c} (perim3 a b c) := by
    simpa only [Set.insert_eq_of_mem (Set.mem_singleton c)] using width_triangle a b c
  simpa only [and_self] using tp_copy_two hi hj hv hu hg hg he hw ht

private theorem tpExtendWire {X I : Type} [Finite X] [Finite I]
    {L : Layout Plane X} {a b d e : Plane} {v u v' u' : X → I}
    (hv : L.At a v) (hu : L.At b u) (hv' : L.At d v') (hu' : L.At e u') :
    TP L (fun x => wire I ℂ (v' x, v x) * wire I ℂ (u' x, u x))
      ((dist d a + dist e b) * bits I) := by
  rw [add_mul]
  exact ((tp_wire d a I).pull (hv'.local_atom.prod hv.local_atom)).mul
    ((tp_wire e b I).pull (hu'.local_atom.prod hu.local_atom))

/-- The two discarded top labels, the two returned wires, and the old central wire. -/
private abbrev MoveInternal (A : Type) :=
  Pair A × ((Pair A × Pair A) × Pair (Pair A))

theorem tp_first {A : Type} [AddCommGroup A] [Fintype A]
    (M : PhaseMat A) (s : ℝ) (p q d : Plane) (P : ℝ)
    (hi : TP (rectangle s A) (charged M) P) :
    TP ((lines p (bot s) q (bot (-s)) A).prod (Layout.wire d (-d) (Gate A)))
      (tmul (phase M) (wire (Gate A) ℂ)) (P +
        (perim3 (top s) (bot s) p + perim3 (top (-s)) (bot (-s)) q +
        (dist d (top s) + dist (-d) (bot s)) +
        (dist d (top (-s)) + dist (-d) (bot (-s))) +
        2 * (dist d cent + dist (-d) 0)) * bits A) := by
  let output := (lines p (bot s) q (bot (-s)) A).prod (Layout.wire d (-d) (Gate A))
  let internal : Layout Plane (MoveInternal A) :=
    ((Layout.atom (top s) A).prod (Layout.atom (top (-s)) A)).prod
      (((Layout.wire (top s) (bot s) A).prod (Layout.wire (top (-s)) (bot (-s)) A)).prod
        (Layout.wire cent 0 (Pair A)))
  let L := output.prod internal
  let source (x : Tile A × MoveInternal A) : Stage A :=
    (((x.2.1.1, x.1.1.1.2), (x.2.1.2, x.1.1.2.2)), x.2.2.2)
  have hsource : TP L (fun x => charged M (source x)) P :=
    hi.pull (fun _ _ _ h => ⟨⟨⟨h.2.1.1, h.1.1.1.2⟩, ⟨h.2.1.2, h.1.1.2.2⟩⟩, h.2.2.2⟩)
  have hphase (x : Tile A × MoveInternal A) (hx : charged M (source x) ≠ 0) :
      x.2.1.1 = x.1.1.1.2 ∧ x.2.1.2 = x.1.1.2.2 := by
    by_contra hn
    exact hx (by simp [source, charged, phase, hn])
  have hleft := tpCopyAt (L := L) (a := top s) (b := bot s) (c := p)
    (i := fun x => x.2.1.1) (j := fun x => x.1.1.1.2)
    (v := fun x => x.2.2.1.1.1) (u := fun x => x.2.2.1.1.2) (g := fun x => x.1.1.1.1)
    (fun _ _ h => h.2.1.1 rfl) (fun _ _ h => h.1.1.1.2 rfl)
    (fun _ _ h => h.2.2.1.1.1 rfl) (fun _ _ h => h.2.2.1.1.2 rfl)
    (fun _ _ h => h.1.1.1.1 rfl) (fun x hx => (hphase x hx).1) hsource
  have hright := tpCopyAt (L := L) (a := top (-s)) (b := bot (-s)) (c := q)
    (i := fun x => x.2.1.2) (j := fun x => x.1.1.2.2)
    (v := fun x => x.2.2.1.2.1) (u := fun x => x.2.2.1.2.2) (g := fun x => x.1.1.2.1)
    (fun _ _ h => h.2.1.2 rfl) (fun _ _ h => h.1.1.2.2 rfl)
    (fun _ _ h => h.2.2.1.2.1 rfl) (fun _ _ h => h.2.2.1.2.2 rfl)
    (fun _ _ h => h.1.1.2.1 rfl)
    (fun x hx => (hphase x (mul_ne_zero_iff.mp hx).1).2) hleft
  have hleftWire := tpExtendWire (L := L) (a := top s) (b := bot s) (d := d) (e := -d)
    (v := fun x => x.2.2.1.1.1) (u := fun x => x.2.2.1.1.2)
    (v' := fun x => x.1.2.1.1.1) (u' := fun x => x.1.2.2.1.1)
    (fun _ _ h => h.2.2.1.1.1 rfl) (fun _ _ h => h.2.2.1.1.2 rfl)
    (fun _ _ h => congrArg (fun y : Gate A => y.1.1) (h.1.2.1 rfl))
    (fun _ _ h => congrArg (fun y : Gate A => y.1.1) (h.1.2.2 rfl))
  have hrightWire := tpExtendWire (L := L) (a := top (-s)) (b := bot (-s)) (d := d) (e := -d)
    (v := fun x => x.2.2.1.2.1) (u := fun x => x.2.2.1.2.2)
    (v' := fun x => x.1.2.1.1.2) (u' := fun x => x.1.2.2.1.2)
    (fun _ _ h => h.2.2.1.2.1 rfl) (fun _ _ h => h.2.2.1.2.2 rfl)
    (fun _ _ h => congrArg (fun y : Gate A => y.1.2) (h.1.2.1 rfl))
    (fun _ _ h => congrArg (fun y : Gate A => y.1.2) (h.1.2.2 rfl))
  have hcentralWire := tpExtendWire (L := L) (a := cent) (b := 0) (d := d) (e := -d)
    (v := fun x => x.2.2.2.1) (u := fun x => x.2.2.2.2)
    (v' := fun x => x.1.2.1.2) (u' := fun x => x.1.2.2.2)
    (fun _ _ h => h.2.2.2.1 rfl) (fun _ _ h => h.2.2.2.2 rfl)
    (fun _ _ h => congrArg (fun y : Gate A => y.2) (h.1.2.1 rfl))
    (fun _ _ h => congrArg (fun y : Gate A => y.2) (h.1.2.2 rfl))
  have hnetwork := ((hright.mul hleftWire).mul hrightWire).mul hcentralWire
  refine (hnetwork.contract.congr (fun z => ?_)).mono (le_of_eq ?_)
  · -- The only possible nonzero summand has every internal label fixed.
    let y : MoveInternal A :=
      ((z.1.1.1, z.1.2.1),
        (((z.2.1.1.1, z.2.2.1.1), (z.2.1.1.2, z.2.2.1.2)), (z.2.1.2, z.2.2.2)))
    rw [Finset.sum_eq_single y]
    · by_cases hl : z.2.1.1.1 = z.2.2.1.1 <;>
        by_cases hr : z.2.1.1.2 = z.2.2.1.2 <;>
        simp [y, source, charged, phase, wire, Prod.ext_iff, hl, hr]
    · intro w _ hwy
      by_contra hn
      simp only [mul_ne_zero_iff, wire, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not] at hn
      exact hwy (by simp [y, Prod.ext_iff, hn])
    · simp
  · rw [bits_prod]
    ring

end WalshRank.Bridge
