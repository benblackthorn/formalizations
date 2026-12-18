module

public import ConductorDescent.SmallNorm.SeptPacking
public import ConductorDescent.SmallNorm.SeptLookup
public import ConductorDescent.SmallNorm.SeptLag

/-!
# Matching physical lags in two sets of coordinates

Applying the same change of clock to both columns amounts to
reindexing the lags. The seventh-root congruence therefore gives
complementary contrasts whenever the final clocks agree. In the
other direction complementary principal columns give the
principal congruence in that common clock.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

universe u

open Boundary

variable {G : Type u} [Group G] [Fintype G] {e f : Fin 10 ≃ G} {d : Bool}
  {g h : Action d} {x y : G} {A B : G → ℂ} {q : ℂ} {p r l n : ℕ}
  {a b : Counts} {u v : ℕ → ℕ}

private def rotated (g : Action d) (a : Counts) (j : ℕ) := number 512 (a j ∘ lag g)

private theorem rotate_reads (c : Clock d e) (g : Action d)
    (h : Reads (ratios (based e x A) d q) u) :
    Reads (ratios (based (clockAt e g) x A) d q) (rotated g (ratios (based e x A) d q)) := by
  have eq (j : ℕ) :
      ratios (based (clockAt e g) x A) d q j = ratios (based e x A) d q j ∘ lag g := by
    funext i
    simp only [ratios, Function.comp_apply, ← (changed c g).count, ← c.count, lag_succ]
    rfl
  exact ⟨fun j _ => by rw [eq]; rfl, fun j hj i => by rw [eq]; exact h.bound j hj _⟩

private theorem pair_columns (x : Reads a u) :
    Columns (pair 1 u) (digit 1 a 1) (digit 1 a 2) :=
  ⟨pair_eq x le_rfl, fun _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 5)),
    fun _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 5))⟩

private def residue (a b : Counts) (j : ℕ) (i : Fin 9) :=
  (digit 1 a j i + 7 - digit 0 b j i) % 5

private theorem contrast_columns (x : Reads a u) (y : Reads b v) :
    Columns (contrast (pair 1 u) (pair 0 v)) (residue a b 1) (residue a b 2) := by
  refine ⟨?_, fun _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 5)),
    fun _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 5))⟩
  rw [contrast_eq x y, reduced, reduced]
  rfl

private theorem viewed_pair (g : Action d) (x : Reads a u) :
    view d g (pair 1 u) = pair 1 (rotated g a) := by
  have x' : Reads (fun j => a j ∘ lag g) (rotated g a) :=
    ⟨fun _ _ => rfl, fun j hj _ => x.bound j hj _⟩
  exact ((pair_columns x).view g).eq.trans (pair_columns x').eq.symm

private theorem viewed_contrast (g : Action d) (x : Reads a u) (y : Reads b v) :
    view d g (contrast (pair 1 u) (pair 0 v)) =
      contrast (pair 1 (rotated g a)) (pair 0 (rotated g b)) := by
  have x' : Reads (fun j => a j ∘ lag g) (rotated g a) :=
    ⟨fun _ _ => rfl, fun j hj _ => x.bound j hj _⟩
  have y' : Reads (fun j => b j ∘ lag g) (rotated g b) :=
    ⟨fun _ _ => rfl, fun j hj _ => y.bound j hj _⟩
  exact ((contrast_columns x y).view g).eq.trans (contrast_columns x' y').eq.symm

theorem delta_packed (loopsRead : Reads a (loops p)) (matchRead : Reads b (gather p l)) :
    ∃ i j, Columns (delta p l) i j := ⟨_, _, contrast_columns loopsRead matchRead⟩

theorem matched (hU : Uniform A B) (ca : Clock d e) (cb : Clock d f)
    (same : clockAt e g = clockAt f h) (hq : q ∈ roots 7) (ne : q ≠ 1)
    (a0 : Reads (ratios (based e x A) d 1) (loops p))
    (b0 : Reads (ratios (based f y B) d 1) (loops r))
    (a1 : Reads (ratios (based e x A) d q) (gather p l))
    (b1 : Reads (ratios (based f y B) d q) (gather r n)) :
    view d g (delta p l) + view d h (delta r n) = both := by
  change view d g (contrast (pair 1 (loops p)) (pair 0 (gather p l))) +
    view d h (contrast (pair 1 (loops r)) (pair 0 (gather r n))) = both
  rw [viewed_contrast g a0 a1, viewed_contrast h b0 b1]
  have v := rotate_reads ca g a0
  have w := rotate_reads ca g a1
  rw [same] at v w
  exact contrast_sum v (rotate_reads cb h b0) w (rotate_reads cb h b1)
    (principal_contrast hU (changed cb h) x y hq ne)

private theorem recover (a0 : Reads a u) (b0 : Reads b v)
    (sum : pair 1 u + pair 1 v = both) : Balanced 1 a b := by
  intro j hj lj r
  have plus : digit 1 a j r + digit 1 b j r = 4 := by
    have eq := (pair_columns a0).sum (pair_columns b0) sum r
    rcases show j = 1 ∨ j = 2 by omega with rfl | rfl
    · exact eq.1
    exact eq.2
  have := a0.bound j lj r
  have := b0.bound j lj r
  unfold digit at plus
  omega

theorem recover_principal (ca : Clock d e) (cb : Clock d f) (same : clockAt e g = clockAt f h)
    (a0 : Reads (ratios (based e x A) d 1) (loops p))
    (b0 : Reads (ratios (based f y B) d 1) (loops r))
    (sum : view d g (pair 1 (loops p)) + view d h (pair 1 (loops r)) = both) :
    Balanced 1 (ratios (based (clockAt f h) x A) d 1)
      (ratios (based (clockAt f h) y B) d 1) := by
  rw [viewed_pair g a0, viewed_pair h b0] at sum
  have v := rotate_reads ca g a0
  rw [same] at v
  exact recover v (rotate_reads cb h b0) sum

theorem starting_site (c : Clock d e) (A : G → ℂ) (q : ℂ) (x y : G) :
    ratios (based e x A) d q = ratios (based e y A) d q := by
  funext j r
  simp only [ratios, ← c.count]

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
