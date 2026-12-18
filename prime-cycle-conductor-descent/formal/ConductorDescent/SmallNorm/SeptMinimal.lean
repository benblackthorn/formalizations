module

public import ConductorDescent.SmallNorm.SeptRenaming
public import ConductorDescent.SmallNorm.SeptProgram
import ConductorDescent.SmallNorm.FibreWalk

/-!
# A least word and a word in fixed coordinates

With the starting point fixed, choose a least encoding over
the changes of clock. No witness can skip this word. When
using the single-edge test we instead fix the clock, so that
the two words use exactly the same lag coordinates.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

universe u

variable {G : Type u} [Group G] [Fintype G] {e : Fin 10 ≃ G} {d : Bool}
  {k w f : ℕ} {t : Fin 18} {W V : Fin 10 → ℕ} {A : G → ℂ}

private theorem no_earlier (g : Action d) (read : ∀ i : Fin 10, Time.digit w i.val = W i)
    (other : V = rename f ∘ W ∘ site g)
    (small : ∀ i : Fin 10, i.val < 10 → V i < W i →
      ∃ j : Fin 10, j.val < i.val ∧ W j < V j)
    (n : ℕ) (low : n ≤ 10) (prior : ∀ j : Fin 10, j.val < 10 - n → W j = V j) :
    earlier d w g f n = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin 10 := ⟨9 - n, by omega⟩
    have hi : i.val = 9 - n := rfl
    have eq : rename f (Time.digit w (timeIndex d g i.val)) = V i := by
      rw [other, Function.comp_apply, Function.comp_apply, ← read (site g i)]
      rfl
    have le : W i ≤ V i := by
      by_contra! h
      obtain ⟨j, hj, lt⟩ := small i i.isLt h
      exact lt.ne (prior j (by omega))
    rw [earlier, ← hi]
    dsimp only
    rw [eq, read]
    by_cases same : V i = W i
    · have next : ∀ j : Fin 10, j.val < 10 - n → W j = V j := by
        intro j hj
        rcases lt_or_eq_of_le (show j.val ≤ i.val by omega) with h | h
        · exact prior j (by omega)
        rw [Fin.ext h, same]
      simp [same, ih (by omega) next]
    simp [le.not_gt, same]

/-- Completion of the inventory checks in one group. -/
@[expose]
def Complete (d : Bool) := ∀ t, checkAll d t = true

theorem minimal_word (c : Clock d e) (odd : Odd k) (dvd : 3 ∣ k)
    (p : Inventory k (Boundary.rowBag A)) (all : Complete d) :
    ∃ x, ∃ g : Action d, ∃ m H w u, Bases k m H ∧ Spells m H (based (clockAt e g) x A) w ∧
      permits (choose d) d m (record d w) u = true := by
  obtain ⟨x, t, Y, M, enc⟩ := encoding c odd p
  let P (V : Fin 10 → ℕ) := ∃ g : Action d, ∃ K, Encoding k t (based (clockAt e g) x A) V K
  have someWord : ∃ V, P V := ⟨Y, start d, M, by rw [unchanged]; exact enc⟩
  obtain ⟨W, ⟨g, H, a⟩, small⟩ := least_word P someWord 10 le_rfl
  have o := ordered_of_least a dvd (fun V h => small V ⟨g, h⟩)
  obtain ⟨read, sp, ok⟩ := traversal a o (evaluate d t) (all t)
  let w := number 16 W
  let z := (choose d).choice.read 12 w
  refine ⟨x, g, _, _, _, z, a.bases, sp, ?_⟩
  have pass := ((Bool.and_eq_true _ _).mp ok).2
  change (if z < 16 then _ else skip d t w (z - 16)) = true at pass
  by_cases hz : z < 16
  · rwa [ite_eq_left hz] at pass
  have skipped : skip d t w (z - 16) = true := by rwa [ite_eq_right hz] at pass
  simp only [skip, Bool.and_eq_true, decide_eq_true_eq] at skipped
  let i : Action d := ⟨(z - 16) % 20, skipped.1.1⟩
  let r : Fin (fan t) := ⟨(z - 16) / 20, skipped.1.2⟩
  obtain ⟨K, b⟩ := rename_word (move_sites a i) dvd r
  have next : P (rename (label t r) ∘ W ∘ site i) := by
    obtain ⟨j, comp⟩ := compose e g i
    exact ⟨j, K, by rw [← comp]; exact b⟩
  have rejected := no_earlier i read (f := label t r) rfl (small _ next) 10 le_rfl
    (by intro j hj; omega)
  exact absurd skipped.2 (Bool.eq_false_iff.mp rejected)

theorem fixed_word (c : Clock d e) (odd : Odd k) (dvd : 3 ∣ k)
    (p : Inventory k (Boundary.rowBag A)) (all : Complete d)
    (base : ∀ t, check (seed t) d = true) :
    ∃ x m H w, Bases k m H ∧ Spells m H (based e x A) w ∧ test d m w = true ∧
      (m = 4 → 2 ≤ role (useFilter d) (principal (loops (record d w))) →
        singleTest (choose d) (record d w) = true) := by
  obtain ⟨x, t, Y, M, enc⟩ := encoding c odd p
  obtain ⟨W, K, a, o⟩ := ordered enc dvd
  obtain ⟨_, sp, ok⟩ := traversal a o (evaluate d t) (all t)
  refine ⟨x, _, _, _, a.bases, sp,
    (traversal a o (test d (seed t).groups) (base t)).2.2, ?_⟩
  intro four large
  have pass := ((Bool.and_eq_true _ _).mp ok).1
  simpa only [four, bne_self_eq_false, Bool.false_or, decide_eq_false (not_lt_of_ge large)]
    using pass

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
