module

public import ConductorDescent.SmallNorm.TernaryBounds

/-!
# Traversing the last five positions

After four choices there are five unused indices. List them once and
try the orders allowed by the same restrictions. The original
traversal suffices for any other list length.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

/-- All occurrences required to block this choice are still unused. -/
@[expose]
def blocked (m r x : ℕ) : Bool :=
  let v := support m x
  (r &&& v) == v

/-- For each allowed first choice, test the resulting order of the last two indices. -/
@[expose]
def last2 (m r x y : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  (blocked m r x || f x y) &&
  (blocked m r y || f y x)

/-- Try each unblocked first choice and test the allowed orders of the remaining pair. -/
@[expose]
def last3 (m r x y z : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  (blocked m r x || last2 m (advance r x) y z (f x)) &&
  (blocked m r y || last2 m (advance r y) x z (f y)) &&
  (blocked m r z || last2 m (advance r z) x y (f z))

/-- Try each unblocked first choice and test the three remaining indices. -/
@[expose]
def last4 (m r x y z t : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  (blocked m r x || last3 m (advance r x) y z t (f x)) &&
  (blocked m r y || last3 m (advance r y) x z t (f y)) &&
  (blocked m r z || last3 m (advance r z) x y t (f z)) &&
  (blocked m r t || last3 m (advance r t) x y z (f t))

/-- Try each unblocked first choice and test the four remaining indices. -/
@[expose]
def last5 (m r x y z t u : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  (blocked m r x || last4 m (advance r x) y z t u (f x)) &&
  (blocked m r y || last4 m (advance r y) x z t u (f y)) &&
  (blocked m r z || last4 m (advance r z) x y t u (f z)) &&
  (blocked m r t || last4 m (advance r t) x y z u (f t)) &&
  (blocked m r u || last4 m (advance r u) x y z t (f u))

/-- Use the explicit five-index traversal when exactly five indices remain. -/
@[expose]
def fast5 (m r : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  match [2,3,4,5,6,7,8,9,10].filter (fun i => r.testBit i) with
  | [x,y,z,t,u] => last5 m r x y z t u f
  | _ => visit5 m r f

variable {n r k : ℕ} {p : Equiv.Perm (Fin 11)}

private def Covers (p : Equiv.Perm (Fin 11)) (k : ℕ) (xs : List ℕ) : Prop :=
  ∀ j : Fin 11, k ≤ j.val → (p j).val ∈ xs

private theorem Covers.step {xs ys : List ℕ} (h : Covers p k xs) (i : Fin 11) (eq : i.val = k)
    (drop : ∀ x ∈ xs, x = (p i).val ∨ x ∈ ys) : Covers p (k + 1) ys := by
  intro j hj
  exact (drop _ (h j (by omega))).resolve_left fun same =>
    (show j ≠ i by omega) (p.injective (Fin.ext same))

private theorem unblocked (hn : n < 60) (h : First n p) (a : p 0 = 0) (b : p 1 = 1)
    (s : Remaining p k r) (i : Fin 11) (eq : i.val = k) (lo : 2 ≤ k) :
    blocked (limits n) r (p i).val = false := by
  have ok := (List.mem_filter.mp (s.mem hn h a b i eq lo)).2
  simp only [allowed, Bool.and_eq_true, bne_iff_ne] at ok
  simp only [blocked, beq_eq_false_iff_ne]
  exact ok.2

private theorem last2_ok (hn : n < 60) (h : First n p)
    (a : p 0 = 0) (b : p 1 = 1) (s : Remaining p 9 r)
    {x y : ℕ} (l : Covers p 9 [x, y])
    {f : ℕ → ℕ → Bool} (ok : last2 (limits n) r x y f = true) :
    f (p 9).val (p 10).val = true := by
  have mem := l 9 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [last2, Bool.and_eq_true] at ok
  have free := unblocked hn h a b s 9 rfl (by decide)
  rcases mem with rfl | rfl
  · have t0 := ok.1
    rw [free, Bool.false_or] at t0
    have next : Covers p 10 [y] :=
      l.step 9 rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    have eq := next 10 (by decide)
    rw [List.mem_singleton] at eq
    rwa [eq]
  · have t0 := ok.2
    rw [free, Bool.false_or] at t0
    have next : Covers p 10 [x] :=
      l.step 9 rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    have eq := next 10 (by decide)
    rw [List.mem_singleton] at eq
    rwa [eq]

private theorem last3_ok (hn : n < 60) (h : First n p)
    (a : p 0 = 0) (b : p 1 = 1) (s : Remaining p 8 r)
    {x y z : ℕ} (l : Covers p 8 [x, y, z])
    {f : ℕ → ℕ → ℕ → Bool} (ok : last3 (limits n) r x y z f = true) :
    f (p 8).val (p 9).val (p 10).val = true := by
  have mem := l 8 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [last3, Bool.and_eq_true] at ok
  have free := unblocked hn h a b s 8 rfl (by decide)
  rcases mem with rfl | rfl | rfl
  · have t0 := ok.1.1
    rw [free, Bool.false_or] at t0
    have next : Covers p 9 [y, z] :=
      l.step 8 rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    exact last2_ok hn h a b (s.step 8 rfl) next t0
  · have t0 := ok.1.2
    rw [free, Bool.false_or] at t0
    have next : Covers p 9 [x, z] :=
      l.step 8 rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    exact last2_ok hn h a b (s.step 8 rfl) next t0
  · have t0 := ok.2
    rw [free, Bool.false_or] at t0
    have next : Covers p 9 [x, y] :=
      l.step 8 rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    exact last2_ok hn h a b (s.step 8 rfl) next t0

private theorem last4_ok (hn : n < 60) (h : First n p)
    (a : p 0 = 0) (b : p 1 = 1) (s : Remaining p 7 r)
    {x y z t : ℕ} (l : Covers p 7 [x, y, z, t])
    {f : ℕ → ℕ → ℕ → ℕ → Bool} (ok : last4 (limits n) r x y z t f = true) :
    f (p 7).val (p 8).val (p 9).val (p 10).val = true := by
  have mem := l 7 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [last4, Bool.and_eq_true] at ok
  have free := unblocked hn h a b s 7 rfl (by decide)
  rcases mem with rfl | rfl | rfl | rfl
  · have t0 := ok.1.1.1
    rw [free, Bool.false_or] at t0
    have next : Covers p 8 [y, z, t] :=
      l.step 7 rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    exact last3_ok hn h a b (s.step 7 rfl) next t0
  · have t0 := ok.1.1.2
    rw [free, Bool.false_or] at t0
    have next : Covers p 8 [x, z, t] :=
      l.step 7 rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    exact last3_ok hn h a b (s.step 7 rfl) next t0
  · have t0 := ok.1.2
    rw [free, Bool.false_or] at t0
    have next : Covers p 8 [x, y, t] :=
      l.step 7 rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    exact last3_ok hn h a b (s.step 7 rfl) next t0
  · have t0 := ok.2
    rw [free, Bool.false_or] at t0
    have next : Covers p 8 [x, y, z] :=
      l.step 7 rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    exact last3_ok hn h a b (s.step 7 rfl) next t0

private theorem last5_ok (hn : n < 60) (h : First n p)
    (a : p 0 = 0) (b : p 1 = 1) (s : Remaining p 6 r)
    {x y z t u : ℕ} (l : Covers p 6 [x, y, z, t, u])
    {f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (ok : last5 (limits n) r x y z t u f = true) :
    f (p 6).val (p 7).val (p 8).val (p 9).val (p 10).val = true := by
  have mem := l 6 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [last5, Bool.and_eq_true] at ok
  have free := unblocked hn h a b s 6 rfl (by decide)
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · have t0 := ok.1.1.1.1
    rw [free, Bool.false_or] at t0
    have next : Covers p 7 [y, z, t, u] :=
      l.step 6 rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    exact last4_ok hn h a b (s.step 6 rfl) next t0
  · have t0 := ok.1.1.1.2
    rw [free, Bool.false_or] at t0
    have next : Covers p 7 [x, z, t, u] :=
      l.step 6 rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    exact last4_ok hn h a b (s.step 6 rfl) next t0
  · have t0 := ok.1.1.2
    rw [free, Bool.false_or] at t0
    have next : Covers p 7 [x, y, t, u] :=
      l.step 6 rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    exact last4_ok hn h a b (s.step 6 rfl) next t0
  · have t0 := ok.1.2
    rw [free, Bool.false_or] at t0
    have next : Covers p 7 [x, y, z, u] :=
      l.step 6 rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    exact last4_ok hn h a b (s.step 6 rfl) next t0
  · have t0 := ok.2
    rw [free, Bool.false_or] at t0
    have next : Covers p 7 [x, y, z, t] :=
      l.step 6 rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    exact last4_ok hn h a b (s.step 6 rfl) next t0

theorem fast5_ok (hn : n < 60) (h : First n p) (a : p 0 = 0) (b : p 1 = 1)
    (s : Remaining p 6 r) {f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (ok : fast5 (limits n) r f = true) :
    f (p 6).val (p 7).val (p 8).val (p 9).val (p 10).val = true := by
  have cover : Covers p 6 ([2,3,4,5,6,7,8,9,10].filter (fun i => r.testBit i)) := by
    intro j hj
    have v : j ≠ 0 ∧ j ≠ 1 := by omega
    have u : p j ≠ 0 := fun eq => v.1 (p.injective (eq.trans a.symm))
    have w : p j ≠ 1 := fun eq => v.2 (p.injective (eq.trans b.symm))
    have all : ∀ i : Fin 11, i ≠ 0 → i ≠ 1 → i.val ∈ [2,3,4,5,6,7,8,9,10] := by decide
    exact List.mem_filter.mpr ⟨all _ u w, (s j).trans (decide_eq_true hj)⟩
  unfold fast5 at ok
  split at ok
  · rename_i x y z t u eq
    rw [eq] at cover
    exact last5_ok hn h a b s cover ok
  exact visit5_applies hn h a b s ok

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
