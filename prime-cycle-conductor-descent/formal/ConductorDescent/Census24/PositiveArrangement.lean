module

public import ConductorDescent.Census24.PositiveFrame

/-!
# Assigning repeated letters to the two children

At each digit put the slots of the later child first. This
makes all selections for a repeated digit monotone, while
preserving the specified multiplicities.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

/-- A digit together with its membership in the earlier child. -/
abbrev Slot := ℕ × Bool

/-- Place the later child before the earlier child in each block. -/
@[expose]
def arrange (ds : List ℕ) (f g : ℕ → ℕ) : List Slot :=
  ds.flatMap fun d => List.replicate (g d) (d,false) ++ List.replicate (f d) (d,true)

/-- The indicators are nondecreasing within each digit. -/
@[expose]
def ordered (p q : Slot) : Prop := p.1 = q.1 → p.2 = true → q.2 = true

variable {ds : List ℕ} {f g : ℕ → ℕ}

theorem order_perm (x j : ℕ) : (order x j).Perm (List.range 25) := by
  unfold order
  dsimp only
  split
  · rename_i d hd
    exact (List.perm_cons_erase (List.mem_of_find?_eq_some hd)).symm
  exact List.Perm.refl _

theorem arrange_letters (ds : List ℕ) (f g : ℕ → ℕ) :
    (arrange ds f g).map Prod.fst = ds.flatMap fun d => List.replicate (g d+f d) d := by
  simp only [arrange, List.map_flatMap, List.map_append, List.map_replicate, List.replicate_add]

theorem arrange_count (ds : List ℕ) (f g : ℕ → ℕ) :
    (arrange ds f g).countP Prod.snd = (ds.map f).sum := by
  simp [arrange, List.countP_flatMap, Function.comp_def, List.countP_replicate]

theorem arrange_start (ds : List ℕ) (f g : ℕ → ℕ) :
    ((arrange ds f g).getD 0 (0,false)).2 = false ∨
    ((arrange ds g f).getD 0 (0,false)).2 = false := by
  induction ds with
  | nil => exact .inl rfl
  | cons d ds ih =>
    cases hf : f d with
    | succ n =>
      right
      simp [arrange, hf, List.replicate_succ, List.getD]
    | zero =>
      cases hg : g d with
      | succ n =>
        left
        simp [arrange, hg, List.replicate_succ, List.getD]
      | zero => simpa only [arrange, List.flatMap_cons, hf, hg,
          List.replicate_zero, List.nil_append] using ih

theorem arrange_ordered (h : ds.Nodup) (f g : ℕ → ℕ) :
    (arrange ds f g).Pairwise ordered := by
  induction ds with
  | nil => exact List.Pairwise.nil
  | cons d ds ih =>
    obtain ⟨hd,hn⟩ := List.nodup_cons.mp h
    rw [arrange, List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ih hn, ?_⟩
    · simp [List.pairwise_append, List.pairwise_replicate, ordered, List.mem_replicate]
    intro p hp q hq he
    obtain ⟨e,hm,hb⟩ := List.mem_flatMap.mp hq
    have ha : p.1 = d := by
      rcases List.mem_append.mp hp with h|h <;> rw [(List.mem_replicate.mp h).2]
    have hc : q.1 = e := by
      rcases List.mem_append.mp hb with h|h <;> rw [(List.mem_replicate.mp h).2]
    exact (hd ((ha.symm.trans (he.trans hc)).symm ▸ hm)).elim

end ConductorDescent.Pentagon.Positive
