module

public import ConductorDescent.Interval.TriangleRows
public import ConductorDescent.Interval.TriangleSorting

/-!
# Placing the eight row entries in the position table

Translate one of the two marked letters to the origin and then
choose the two unmarked phases as the first encounters with their
respective triangles. No uniqueness of the partition is required.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

/-- The explicit array before restoring the original positions. -/
@[expose]
noncomputable def array (a b : ℂ) : Fin 8 → ℂ :=
  ![root 3, root 3 ^ 2, a, a * root 3, a * root 3 ^ 2, b, b * root 3, b * root 3 ^ 2]

private theorem choose_first (W : Fin 8 → ℂ) {a b : ℂ}
    (h : bag W 2 = cycleBag 3 a + cycleBag 3 b) :
    ∃ c, bag W 3 = W 2 * root 3 ::ₘ W 2 * root 3 ^ 2 ::ₘ cycleBag 3 c := by
  rw [step _ (by decide : 2 < 8)] at h
  have mem : W 2 ∈ cycleBag 3 a + cycleBag 3 b := h ▸ Multiset.mem_cons_self _ _
  have eq : ∃ c, W 2 ::ₘ bag W 3 = cycleBag 3 (W 2) + cycleBag 3 c := by
    rcases Multiset.mem_add.mp mem with l | r
    · exact ⟨b, by rw [← rotate_cycle l]; exact h⟩
    · exact ⟨a, by rw [← rotate_cycle r, add_comm]; exact h⟩
  obtain ⟨c, hc⟩ := eq
  exact ⟨c, by simpa only [triangle (W 2), Multiset.cons_add, zero_add,
    Multiset.cons_inj_right] using hc⟩

private theorem choose_second (W : Fin 8 → ℂ) {b : ℂ}
    (h : bag W 5 = cycleBag 3 b) :
    bag W 6 = W 5 * root 3 ::ₘ W 5 * root 3 ^ 2 ::ₘ 0 := by
  rw [step _ (by decide : 5 < 8)] at h
  have mem : W 5 ∈ cycleBag 3 b := h ▸ Multiset.mem_cons_self _ _
  rw [rotate_cycle mem, triangle] at h
  exact (Multiset.cons_inj_right _).mp h

private theorem back (W : Fin 8 → ℂ) {n : ℕ} (h : n < 8) (j : Fin (8 - n))
    (x : Fin 8) (hx : x.val < n) :
    (W ∘ Equiv.swap ⟨n, h⟩ (atOffset n j)) x = W x := by
  rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
  · simp [Fin.ext_iff]
    omega
  · simp [Fin.ext_iff, atOffset]
    omega

private theorem sorting (W : Fin 8 → ℂ) {a b : ℂ}
    (first : W 0 = root 3)
    (rest : bag W 1 = root 3 ^ 2 ::ₘ (cycleBag 3 a + cycleBag 3 b)) :
    ∃ i u v, (∃ x, u = W x) ∧ (∃ x, v = W x) ∧ W = arrange i (array u v) := by
  obtain ⟨c, h1, t1⟩ := extract W (by decide : 1 < 8) rest
  let W₁ := W ∘ Equiv.swap (1 : Fin 8) (atOffset 1 c)
  obtain ⟨z, t2⟩ := choose_first W₁ t1
  obtain ⟨d, h3, t3⟩ := extract W₁ (by decide : 3 < 8) t2
  let W₃ := W₁ ∘ Equiv.swap (3 : Fin 8) (atOffset 3 d)
  obtain ⟨e, h4, t4⟩ := extract W₃ (by decide : 4 < 8) t3
  let W₄ := W₃ ∘ Equiv.swap (4 : Fin 8) (atOffset 4 e)
  obtain ⟨f, h6, t6⟩ := extract W₄ (by decide : 6 < 8) (choose_second W₄ t4)
  let W₆ := W₄ ∘ Equiv.swap (6 : Fin 8) (atOffset 6 f)
  have done : W₆ 7 = W₄ 5 * root 3 ^ 2 := by
    change bag W₆ 7 = _ at t6
    rw [step _ (by decide : 7 < 8)] at t6
    have zero : bag W₆ 8 = 0 := by
      simp [bag, show Triangles.rest 8 = ∅ by decide]
    rw [zero] at t6
    exact (Multiset.cons_inj_left _).mp t6
  have before (x : Fin 8) (h : x.val < 6) : W₆ x = W₄ x :=
    back W₄ (n := 6) (by decide) f x h
  have early (x : Fin 8) (h : x.val < 4) : W₄ x = W₃ x :=
    back W₃ (n := 4) (by decide) e x h
  have start (x : Fin 8) (h : x.val < 3) : W₃ x = W₁ x :=
    back W₁ (n := 3) (by decide) d x h
  have sorted : W₆ = array (W₁ 2) (W₄ 5) := by
    funext x
    fin_cases x
    · exact (before 0 (by decide)).trans ((early 0 (by decide)).trans
        ((start 0 (by decide)).trans ((back W (n := 1) (by decide) c 0 (by decide)).trans first)))
    · exact (before 1 (by decide)).trans ((early 1 (by decide)).trans
        ((start 1 (by decide)).trans h1))
    · exact (before 2 (by decide)).trans ((early 2 (by decide)).trans (start 2 (by decide)))
    · exact (before 3 (by decide)).trans ((early 3 (by decide)).trans h3)
    · exact (before 4 (by decide)).trans h4
    · exact before 5 (by decide)
    · exact h6
    · exact done
  refine ⟨(c, d, e, f), W₁ 2, W₄ 5, ⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩
  rw [← sorted]
  funext x
  simp [arrange, W₆, W₄, W₃, W₁]

/-- A translation and one layout suffice for the two unknown phases. -/
theorem layout {k : ℕ} (ko : Odd k) (dv : 3 ∣ k) {A : CyclicTime 8 → ℂ}
    (row : IsRow k A) (sum : rowSum A = -1) :
    ∃ t : CyclicTime 8, ∃ i, ∃ u ∈ roots k, ∃ v ∈ roots k,
      (fun x : Fin 8 => A (Multiplicative.ofAdd (α := ZMod 8) x * t)) =
        arrange i (array u v) := by
  obtain ⟨a, b, h⟩ := inventory ko dv (G := CyclicTime 8)
    (by simp [Fintype.card_multiplicative,ZMod.card]) row sum
  have hit : root 3 ∈ rowBag A := h ▸ Multiset.mem_cons_self _ _
  obtain ⟨t, _, ht⟩ := Multiset.mem_map.mp hit
  let e := (Multiplicative.ofAdd : Fin 8 ≃ CyclicTime 8).trans (Equiv.mulRight t)
  let W := A ∘ e
  have eq : bag W 0 = rowBag A := by
    have order : (rest 0).map e.toEmbedding = Finset.univ := by
      simp [rest]
    exact (Multiset.map_map A e (rest 0).val).symm.trans
      (congrArg (fun s : Finset (CyclicTime 8) => s.val.map A) order)
  have first : W 0 = root 3 := (congrArg A (one_mul t)).trans ht
  have tail := eq.trans h
  rw [step _ (by decide : 0 < 8), show W ⟨0, _⟩ = root 3 from first] at tail
  obtain ⟨i, u, v, ⟨x, rfl⟩, ⟨y, rfl⟩, sorted⟩ :=
    sorting W first ((Multiset.cons_inj_right _).mp tail)
  exact ⟨t, i, W x, row _, W y, row _, sorted⟩

end ConductorDescent.Interval.Triangles
