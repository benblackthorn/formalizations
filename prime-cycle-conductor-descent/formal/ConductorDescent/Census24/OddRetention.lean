module

public import ConductorDescent.Census24.OddEdgeCut
public import ConductorDescent.Census24.OddSignCut
public import ConductorDescent.Census24.OddTables

/-!
# Keeping only the required inventory pairs

A nonzero instruction gives an edge or a sign obstruction.
With instruction zero the row pair must be recorded verbatim
in the output.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Template

/-- The selected local obstruction on a decoded template. -/
@[expose]
def cut (q k : ℕ) (z : Template) : Bool :=
  if k%2 == 1 then signCut q (k/2) z.1 z.2 else
    let x := k/4%64
    let y := k/256
    if k%4 == 2 then edgeCut q x y z.1 z.2 else edgeCut q x y z.2 z.1

/-- Check the output records and the packed list of cuts. -/
@[expose]
def scan (q : ℕ) (p : List ℕ) : List Template → ℕ → List Template → Bool
  | [], _, _ => true
  | t::ts, ns, out =>
    let k := ns &&& (2^64-1)
    let z := readRows q p t
    if k == 0 then
      match out with
      | [] => false
      | w::ws => w == z && scan q p ts (ns >>> 64) ws
    else cut q k z && scan q p ts (ns >>> 64) out

/-- All inventory pairs on the list have been ruled out. -/
@[expose]
def NoInventory (q : ℕ) (ts : List Template) : Prop :=
  ∀ t ∈ ts, ¬Printed q t

variable {q k : ℕ} {p : List ℕ} {z : Template} {ts out : List Template}

private theorem cut_sound [NeZero q] (hq : q.Coprime 5) (hc : Criterion 2)
    (h : cut q k z = true) : ¬ Printed q z := by
  unfold cut at h
  split at h
  · exact sign_cut hq hc h
  intro hp
  obtain ⟨xs,ys,ht,ha,hb⟩ := hp
  split at h
  · obtain ⟨_,_,he⟩ := edge_cut h ha hb
    exact (ht.candidate hq hc).first _ _ he
  obtain ⟨_,_,he⟩ := edge_cut h hb ha
  exact (ht.candidate hq hc).second _ _ he

private theorem scan_sound [NeZero q] (hq : q.Coprime 5) (hc : Criterion 2)
    (h : scan q p ts k out = true) (he : NoInventory q out) :
    ∀ t ∈ ts, ¬Printed q (readRows q p t) := by
  induction ts generalizing k out with
  | nil => simp
  | cons t ts ih =>
    rw [scan.eq_def] at h
    dsimp only at h
    split at h
    · cases out with
      | nil => contradiction
      | cons w ws =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl,hr⟩ := h
        exact List.forall_mem_cons.mpr ⟨he _ (by simp),
          ih hr (fun x hx => he x (List.mem_cons_of_mem _ hx))⟩
    rw [Bool.and_eq_true] at h
    exact List.forall_mem_cons.mpr ⟨cut_sound hq hc h.1,ih h.2 he⟩

theorem excluded [Fact q.Prime] (hq : q.Coprime 5) (hn : 2 < q) (hc : Criterion 2)
    (hd : p.Nodup) (h : scan q p (table p.length) k out = true) (he : NoInventory q out) :
    ¬ Uses q p :=
  no_palette hq hn hd (scan_sound hq hc h he)

end ConductorDescent.Census24.OddLabels
