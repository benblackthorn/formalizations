module

public import ConductorDescent.Census24.OddTrial
public import ConductorDescent.Census24.OddProfile
public import ConductorDescent.Census24.OddMomentOrbit
public import ConductorDescent.Census24.Coverage

/-!
# Aligning a candidate lift

All but seven representatives already have the desired parity
column. On each exceptional representative the first moments
will force triviality.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

/-- The seven rows of the table left to the first-moment argument. -/
@[expose]
def exceptional (i : Fin 34) : Bool := i.val < 6 || i.val == 24

/-- Exactness on the seven exceptional representatives. -/
@[expose]
def Seven (q : ℕ) : Prop :=
  ∀ i, exceptional i = true → Exact q (Census.seed i)

private theorem regular : ∀ i : Fin 34, exceptional i = false →
    Profile (Census.seed i).1 ∧ Profile (Census.seed i).2 := by decide +kernel

variable {q : ℕ} {u v : Word q} {xs ys : Slots q}

theorem dichotomy (hc : BaseBound) (he : Seven q) {p : Census.Words}
    (hp : Census.Valid p) : Exact q p ∨ (Aligned p.1 ∧ Aligned p.2) := by
  obtain ⟨i,hi⟩ := reached hc hp
  cases hd : exceptional i
  · obtain ⟨h₁,h₂⟩ := regular i hd
    exact .inr (aligned_reaches ⟨h₁.aligned,h₂.aligned⟩ hi)
  exact .inl ((he i hd).reaches hi)

private def move (s : ZMod 24) (u : Word q) : Word q := fun i => u (i+s)

private theorem move_count (s : ZMod 24) (u : Word q) (d : Digit q) :
    number (move s u) d = number u d :=
  Equiv.sum_comp (Equiv.addRight s) (fun i => if u i = d then 1 else 0)

private theorem move_fixed (s t : ZMod 24) (u : Word q) (d : Digit q) :
    fixed (differences (move s u) t) d = fixed (differences u t) d := by
  have hh : differences (move s u) t = move s (differences u t) := by
    funext i
    simp only [differences, move, sub_add_eq_add_sub]
  rw [hh, fixed, fixed, move_count]

private theorem move_complete (s : ZMod 24) (h : Complete u) : Complete (move s u) := by
  intro d e hg
  rw [move_count, move_count]
  exact h _ _ hg

private theorem move_listed (s : ZMod 24) (h : Listed u xs) : Listed (move s u) xs :=
  ⟨h.length,fun x => by rw [move_count, h.count]⟩

variable [Fact q.Prime]

theorem Trial.aligned (h : Trial xs ys) (hq : q.Coprime 5) (hc : BaseBound) (he : Seven q) :
    ∃ u v : Word q, Complete u ∧ Complete v ∧ Pooled u v ∧ Listed u xs ∧ Listed v ys ∧
      Profile (reduce q ∘ u) ∧ Profile (reduce q ∘ v) := by
  obtain ⟨u,v,hu,hv,hp,ha,hb⟩ := h.realized
  rcases dichotomy hc he (source_valid hq hu hv hp) with hm|⟨⟨s,hs⟩,t,ht⟩
  · obtain ⟨h₁,h₂⟩ := hm _ _ (fits_words hq hu hv hp)
    have h₃ := (ha.pure hq hu).mp (fun i => label_zero.mpr (congrFun h₁ i))
    have h₄ := (hb.pure hq hv).mp (fun i => label_zero.mpr (congrFun h₂ i))
    obtain ⟨x,hx,hn⟩ := h.active
    exact (hn ((List.mem_append.mp hx).elim (h₃ x) (h₄ x))).elim
  refine ⟨move s u,move t v,move_complete s hu,move_complete t hv,?_,
    move_listed s ha,move_listed t hb,hs,ht⟩
  rw [pooled_iff] at hp ⊢
  intro r hr a b hg
  rw [move_fixed, move_fixed, move_fixed, move_fixed]
  exact hp _ hr _ _ hg

end ConductorDescent.Census24.OddLabels
