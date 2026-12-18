module

public import ConductorDescent.SmallNorm.TernaryOrderings

/-!
# The lists of possible fifth-root assignments

At most two cosets have more than one fifth-root label.
They occur consecutively in these templates. In the first of
them the first two labels have fixed values, and in the second
the first label has fixed value zero. Permutations differing
only on unused labels need only one representative.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

variable {n x : ℕ}

/-- First coset index reserved for a fifth-root assignment. -/
@[expose]
def lead (n : ℕ) :=
  if n = 13 then 2 else if n ∈ [5, 11, 14, 23, 24, 25, 39, 43] then 1 else 0

/-- Bound on the number of fifth-root labels in the first assigned coset. -/
@[expose]
def width (n : ℕ) :=
  if 22 ≤ n ∧ n ≤ 40 then 5 else if n ∈ [8, 14, 17, 21, 55, 58] then 3 else 2

/-- Bound on the number of fifth-root labels in the next coset. -/
@[expose]
def extra (n : ℕ) :=
  if n ∈ [25, 28, 31] then 5 else if n = 20 then 2 else 1

/-- Bound on the number of fifth-root labels needed in a given coset. -/
def capacity (n c : ℕ) :=
  if c = lead n then width n else if c = lead n + 1 then extra n else 1

theorem capacity_ok (hn : n < 60) (hx : x ∈ template n) :
    (tone x).val < capacity n (x / 15) := by
  have t : ∀ j : Fin 60, (template j.val).all
      (fun i => (tone i).val < capacity j.val (i / 15)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t ⟨n, hn⟩) _ hx)

/-- Representative permutations fixing the first two labels of the leading coset. -/
@[expose]
def firstOptions (b : ℕ) : List ℕ :=
  if b ≤ 2 then [0] else if b = 3 then [0, 2, 4] else [0, 1, 2, 3, 4, 5]

/-- Representative permutations fixing label zero of the following coset. -/
@[expose]
def nextOptions (b : ℕ) : List ℕ :=
  if b ≤ 1 then [0] else if b = 2 then [0, 6, 12, 18] else List.range 24

/-- Pairs of permutation indices, with the first index in the low three bits. -/
@[expose]
def settings (n : ℕ) :=
  (firstOptions (width n)).flatMap fun i => (nextOptions (extra n)).map fun j => i + 8 * j

/-- An unrestricted deck lookup, reducing the index modulo 120. -/
@[expose]
def face (i : ℕ) : Fin 5 → Fin 5 := entry ⟨i % 120, Nat.mod_lt _ (by decide)⟩

theorem face_inj (i : ℕ) : Function.Injective (face i) := entry_inj _

theorem face_zero : ∀ x, face 0 x = x := by decide +kernel

theorem first_option (b : ℕ) (W : Equiv.Perm (Fin 5)) (a : W 0 = 0) (e : W 1 = 1) :
    ∃ i ∈ firstOptions b, i < 8 ∧ ∀ t : Fin 5, t.val < b → face i t = W t := by
  obtain ⟨i, hi, h⟩ := deck_two W a e
  have eq : face i.val = entry i := by simp only [face, Nat.mod_eq_of_lt i.isLt]
  by_cases small : b ≤ 2
  · have f : ∀ j : Fin 6, ∀ t : Fin 5, t.val < 2 → face 0 t = face j.val t := by
      decide +kernel
    refine ⟨0, by simp [firstOptions, small], by decide, fun t ht => ?_⟩
    exact (f ⟨_, hi⟩ t (ht.trans_le small)).trans ((congrFun eq t).trans (h t))
  by_cases three : b = 3
  · subst b
    have f : ∀ j : Fin 6, ∃ k : Fin 6, k.val ∈ firstOptions 3 ∧
        ∀ t : Fin 5, t.val < 3 → face k.val t = face j.val t := by decide +kernel
    obtain ⟨k, mem, ok⟩ := f ⟨_, hi⟩
    exact ⟨_, mem, by omega, fun t ht => (ok t ht).trans ((congrFun eq t).trans (h t))⟩
  exact ⟨i.val, by simp [firstOptions, small, three]; omega, by omega,
    fun t _ => (congrFun eq t).trans (h t)⟩

theorem next_option (b : ℕ) (W : Equiv.Perm (Fin 5)) (a : W 0 = 0) :
    ∃ i ∈ nextOptions b, ∀ t : Fin 5, t.val < b → face i t = W t := by
  obtain ⟨i, hi, h⟩ := deck_zero W a
  have eq : face i.val = entry i := by simp only [face, Nat.mod_eq_of_lt i.isLt]
  by_cases small : b ≤ 1
  · refine ⟨0, by simp [nextOptions, small], fun t ht => ?_⟩
    rw [face_zero, show t = 0 by omega, a]
  by_cases two : b = 2
  · subst b
    have f : ∀ j : Fin 24, ∃ k : Fin 24, k.val ∈ nextOptions 2 ∧
        ∀ t : Fin 5, t.val < 2 → face k.val t = face j.val t := by decide +kernel
    obtain ⟨k, mem, ok⟩ := f ⟨_, hi⟩
    exact ⟨_, mem, fun t ht => (ok t ht).trans ((congrFun eq t).trans (h t))⟩
  exact ⟨i.val, by simp [nextOptions, small, two, hi], fun t _ => (congrFun eq t).trans (h t)⟩

/-- Permutation index used in the given coset at a specified setting. -/
@[expose]
def faceIndex (n k c : ℕ) :=
  if c = lead n then k % 8 else if c = lead n + 1 then k / 8 else 0

/-- Read a symbol after restoring its fifth-root exponent. -/
@[expose]
def tuned (n k x : ℕ) :=
  15 * (x / 15) + 3 * (face (faceIndex n k (x / 15)) (tone x)).val + x % 3

theorem setting (hn : n < 60) (W : Ordering) (a : ∀ c, W c 0 = 0) (e : W (lead n) 1 = 1) :
    ∃ k ∈ settings n, ∀ x ∈ template n, face (faceIndex n k (x / 15)) (tone x) =
      W (x / 15) (tone x) := by
  obtain ⟨i, mem, low, first⟩ := first_option (width n) (W (lead n)) (a _) e
  obtain ⟨j, next, second⟩ := next_option (extra n) (W (lead n + 1)) (a _)
  refine ⟨_, List.mem_flatMap.mpr ⟨_, mem, List.mem_map.mpr ⟨_, next, rfl⟩⟩, fun x hx => ?_⟩
  have cap := capacity_ok hn hx
  by_cases u : x / 15 = lead n
  · simp only [faceIndex, u, ↓reduceIte, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low]
    exact first _ (by simpa [capacity, u] using cap)
  by_cases v : x / 15 = lead n + 1
  · rw [faceIndex, ite_eq_right u, ite_eq_left v, show (i + 8 * j) / 8 = j by omega, v]
    exact second _ (by simpa [capacity, v] using cap)
  simp only [capacity, ite_eq_right u, ite_eq_right v] at cap
  simp only [faceIndex, ite_eq_right u, ite_eq_right v, face_zero, show tone x = 0 by omega, a]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
