module

public import ConductorDescent.Applications.PlaneMarks
import ConductorDescent.Applications.PlaneRead

/-!
# The correlation sieve in the original variables

At a given difference, indexing an occupied edge by its second
endpoint is a bijection onto the occupied labels whose translate
is occupied as well. Missing translates contribute zero.
-/

public section

namespace ConductorDescent.Plane

open SharpData

variable {u v : Fin 5 → Fin 25} {x : ℕ → ℕ} {t s r i : ℕ} {f g : Fin 25 → Fin 5}

private theorem nodup (x : ℕ → ℕ) (d : ℕ) : (edges x d).Nodup := by
  rw [edges, List.nodup_flatMap]
  constructor
  · intro a _
    exact (List.nodup_range.filter _).map (fun i j he => congrArg Prod.snd he)
  apply List.Pairwise.imp _ List.nodup_range
  intro a b h
  apply List.disjoint_left.mpr
  intro e he he'
  obtain ⟨i, _, he⟩ := List.mem_map.mp he
  obtain ⟨j, _, he'⟩ := List.mem_map.mp he'
  exact h (congrArg Prod.fst (he.trans he'.symm))

private def active (x : ℕ → ℕ) (d : Fin 25) (t r : ℕ) : List (ℕ × ℕ) :=
  (edges x d.val).filter fun e => number t r e.1 != 0 && number t r e.2 != 0

private theorem active_iff (h : Allocation u v x t) (hr : r < 2) (d : Fin 25) (e : ℕ × ℕ) :
    e ∈ (active x d t r).toFinset ↔ (e.1 < 9 ∧ e.2 < 9 ∧ point x e.1 - point x e.2 = d) ∧
      point x e.1 ∈ support (row u v r) ∧ point x e.2 ∈ support (row u v r) := by
  simp only [active, List.mem_toFinset, List.mem_filter, h.edge, Bool.and_eq_true, bne_iff_ne]
  refine and_congr_right fun he => ?_
  rw [← h.hit hr he.1, ← h.hit hr he.2.1]
  omega

private theorem reindex (h : Assignment u v x t f g s) (hr : r < 2) (d : Fin 25) :
    ∑ e ∈ (active x d t r).toFinset,
      sign f g r (point x e.1) * sign f g r (point x e.2) =
    ∑ b ∈ support (row u v r), sign f g r (d + b) * sign f g r b := by
  let T := support (row u v r)
  let S := T.filter fun b => d + b ∈ T
  have he : ∑ b ∈ S, sign f g r (d + b) * sign f g r b =
      ∑ b ∈ T, sign f g r (d + b) * sign f g r b := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun b hb hn => ?_)
    rw [h.absent r hr _ (fun hm => hn (Finset.mem_filter.mpr ⟨hb, hm⟩)), zero_mul]
  refine Eq.trans ?_ he
  refine Finset.sum_bij (fun e _ => point x e.2) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨⟨_, _, hq⟩, hu, hv⟩ := (active_iff h.toAllocation hr d e).mp he
    exact Finset.mem_filter.mpr ⟨hv, by rwa [← sub_eq_iff_eq_add.mp hq]⟩
  · intro i hi j hj he
    obtain ⟨⟨ha, hb, he'⟩, _⟩ := (active_iff h.toAllocation hr d i).mp hi
    obtain ⟨⟨hc, hd, hf⟩, _⟩ := (active_iff h.toAllocation hr d j).mp hj
    refine Prod.ext (h.inj ha hc ?_) (h.inj hb hd he)
    rw [sub_eq_iff_eq_add.mp he', sub_eq_iff_eq_add.mp hf, he]
  · intro b hb
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hb
    obtain ⟨j, hj, rfl⟩ := h.covers _ (row_subset u v r h₁)
    obtain ⟨i, hi, he⟩ := h.covers _ (row_subset u v r h₂)
    refine ⟨(i, j), (active_iff h.toAllocation hr d _).mpr ?_, rfl⟩
    exact ⟨⟨hi, hj, sub_eq_iff_eq_add.mpr he⟩, he.symm ▸ h₂, h₁⟩
  intro e he
  have ht := ((active_iff h.toAllocation hr d e).mp he).1.2.2
  rw [sub_eq_iff_eq_add.mp ht]

private theorem cast_correlation (f g : Fin 25 → Fin 5) (u v : Fin 5 → Fin 25)
    (r : ℕ) (d : Fin 25) :
    (correlation (row u v r) (row f g r) d : ZMod 5) =
      ∑ b ∈ support (row u v r), sign f g r (d + b) * sign f g r b := by
  have he (a : Fin 5) : (a.val : ZMod 5) = (a : ZMod 5) := ZMod.natCast_zmod_val (n := 5) a
  simp only [correlation, Int.cast_sum, Int.cast_mul, Int.cast_natCast, he, sign]

theorem products_at (h : Assignment u v x t f g s) (hr : r < 2) (d : Fin 25) :
    HasValue s (products t r (edges x d.val))
      (correlation (row u v r) (row f g r) d : ZMod 5) := by
  rw [cast_correlation, ← reindex h hr]
  refine total_value h.smallSign ((nodup x d.val).filter _) (fun e he => ?_)
  obtain ⟨⟨hi, hj, _⟩, _⟩ :=
    (active_iff h.toAllocation hr d e).mp (List.mem_toFinset.mpr he)
  exact (h.value hr hi).mul (h.value hr hj)

theorem correlations_at (h : Assignment u v x t f g s) (hp : Parity u v f g)
    (n : ℕ) (hn : n ≤ 12) : (correlations x t n).testBit s = true := by
  induction n with
  | zero => exact all_bit h.smallSign
  | succ n ih =>
    let d : Fin 25 := ⟨n + 1, by omega⟩
    have hd : d ≠ 0 := fun he => Nat.succ_ne_zero n (congrArg Fin.val he)
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr (hp.2.2.2.2.2.1 d hd)
    rw [Int.cast_add] at he
    have hu := (products_at h (r := 0) (by decide) d).add
      (products_at h (r := 1) (by decide) d)
    change HasValue s _ ((correlation u f d : ZMod 5) + (correlation v g d : ZMod 5)) at hu
    rw [he] at hu
    rw [correlations, Nat.testBit_and, ih (by omega), Bool.true_and]
    exact hu

end ConductorDescent.Plane
