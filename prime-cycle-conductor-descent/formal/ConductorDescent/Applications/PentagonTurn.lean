module

public import ConductorDescent.Applications.PentagonFrames
public import ConductorDescent.Applications.PentagonProject
import ConductorDescent.Applications.CensusSets
import ConductorDescent.Boundary.Roots

/-!
# The projected half-turn

The exhibited fifth-root pairs fill the normalized set under its
cardinality bound. All of them have the half-turn symmetry. Pass
this restriction to each compressed row when q is prime to five.
-/

public section

namespace ConductorDescent.Pentagon

/-- Upper bound at the base order. -/
@[expose]
def BaseBound : Prop := (normalizedPairs 5 (CyclicTime 24)).encard ≤ 405504

theorem BaseBound.half (hc : BaseBound) {P : Census.Words} (h : Census.Valid P) :
    Census.Half P := by
  have hζ := Boundary.root_primitive 5 (by decide)
  have hf : (Census.exhibited (Boundary.root 5)).Finite := Set.finite_range _
  have hs : Census.exhibited (Boundary.root 5) ⊆ normalizedPairs 5 (CyclicTime 24) :=
    Census.exhibited_subset hζ (by decide : 1 ≤ 1)
  have he := hf.eq_of_subset_of_encard_le hs (hc.trans (Census.exhibited_count hζ).symm.le)
  obtain ⟨i, hi⟩ := he.symm.subset (h.normalized hζ)
  rw [← Census.evaluate_injective hζ hi]
  exact Census.catalogue_half i

variable {q m : ℕ} [NeZero q] {u v : Word q}

/-- The content of a projected digit at a given column. -/
@[expose]
def projected (F : Frame q m) (j : ZMod m) (d : Digit 1) : ℕ :=
  ∑ x, if reduce q x = d then F j x else 0

/-- Projected multiplicities at columns separated by twelve time steps. -/
@[expose]
def Turns (F : Frame q m) : Prop :=
  ∀ j d, projected F (j+12) d = projected F j (-d)

private theorem projected_columns (u : Word q) (j : ZMod m) (d : Digit 1) :
    projected (columns m u) j d = columns m (reduce q ∘ u) j d := by
  simp only [projected, columns, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : (i.val : ZMod m) = j
  · have hh (x : Digit q) :
        (if reduce q x = d then if u i = x then 1 else 0 else 0 : ℕ) =
          if u i = x then if reduce q x = d then 1 else 0 else 0 := by split_ifs <;> rfl
    simp only [ite_eq_left he, hh, Fintype.sum_ite_eq, Function.comp_apply]
  simp only [ite_eq_right he, ite_self, Finset.sum_const_zero]

theorem turns_of_half (hm : m ∣ 24) (hu : ∀ i, reduce q (u (i+12)) = -reduce q (u i)) :
    Turns (columns m u) := by
  intro j d
  have hc (i : ZMod 24) : (↑(i+12).val : ZMod m) = ↑i.val + 12 := by
    let f := ZMod.castHom hm (ZMod m)
    have he (a : ZMod 24) : f a = a.val := by
      rw [← map_natCast f, ZMod.natCast_zmod_val]
    rw [← he, map_add, he, map_ofNat]
  rw [projected_columns, projected_columns, columns, columns,
    ← Equiv.sum_comp (Equiv.addRight (12 : ZMod 24))]
  have he (x : ZMod 24) : (Equiv.addRight 12) x = x+12 := rfl
  simp only [he, hc, add_left_inj, Function.comp_apply, hu, neg_eq_iff_eq_neg]

theorem BaseBound.turns (hc : BaseBound) (hq : q.Coprime 5) (hm : m ∣ 24)
    (hu : Complete u) (hv : Complete v) (h : Pooled u v) :
    Turns (columns m u) ∧ Turns (columns m v) := by
  have hp := hc.half (source_valid hq hu hv h)
  exact ⟨turns_of_half hm (fun i => (hp i).1), turns_of_half hm (fun i => (hp i).2)⟩

end ConductorDescent.Pentagon
