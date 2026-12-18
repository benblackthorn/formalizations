module

public import ConductorDescent.Applications.CensusMoves

/-!
# Unit actions preserve the histograms

At length twenty-four all units square to one. On the alphabet
we use multiplication by any nonzero residue and its inverse.
-/

public section

namespace ConductorDescent.Census

variable {m : ZMod 24} {k : ZMod 5} {P : Words}

/-- Multiplication by a unit on the twenty-four time sites. -/
@[expose]
def timePerm (hm : m * m = 1) : Equiv.Perm (ZMod 24) :=
  Function.Involutive.toPerm (fun x => m * x)
    (fun x => by simp only [← mul_assoc, hm, one_mul])

private theorem dilation_count (hm : m * m = 1) (w : Word) (t : ZMod 24) (d : ZMod 5) :
    count (difference (fun x => w (m * x)) t) d = count (difference w (m * t)) d := by
  have he : difference (fun x => w (m * x)) t =
      fun x => difference w (m * t) (m * x) := by
    funext x
    rw [difference, difference, mul_add]
  rw [he]
  exact count_pre _ _ (timePerm hm)

theorem Valid.dilate (h : Valid P) (hm : m * m = 1) : Valid (dilate m P) := by
  have hb {w : Word} (b : Balanced w) : Balanced (fun x => w (m * x)) := by
    intro d
    exact congrArg (· + (if d = 0 then 1 else 0))
      (count_pre w d (timePerm hm)) |>.trans (b d)
  refine ⟨hb h.1, hb h.2.1, fun t ht d => ?_⟩
  have hn : m * t ≠ 0 := fun he => ht ((timePerm hm).injective (he.trans (mul_zero m).symm))
  simp only [Census.dilate, dilation_count hm]
  exact h.2.2 _ hn d

private theorem scaled_count (hk : k ≠ 0) (w : Word) (d : ZMod 5) :
    count (fun x => k * w x) d = count w (k ^ 3 * d) := by
  have he : ∀ k : ZMod 5, k ≠ 0 → ∀ x d, k * x = d ↔ x = k ^ 3 * d := by decide
  simp only [count, he k hk]

private theorem scaled_lag (hk : k ≠ 0) (w : Word) (t : ZMod 24) (d : ZMod 5) :
    count (difference (fun x => k * w x) t) d =
      count (difference w t) (k ^ 3 * d) := by
  have he : difference (fun x => k * w x) t = fun x => k * difference w t x := by
    funext x
    rw [difference, difference, mul_sub]
  rw [he, scaled_count hk]

theorem Valid.scale (h : Valid P) (hk : k ≠ 0) : Valid (scale k P) := by
  have he : ∀ k : ZMod 5, k ≠ 0 → ∀ d : ZMod 5, k ^ 3 * d = 0 ↔ d = 0 := by decide
  have hb {w : Word} (b : Balanced w) : Balanced (fun x => k * w x) := by
    intro d
    rw [scaled_count hk]
    simp only [← he k hk d]
    exact b _
  refine ⟨hb h.1, hb h.2.1, fun t ht d => ?_⟩
  simp only [Census.scale, scaled_lag hk]
  simp only [← he k hk d]
  exact h.2.2 t ht _

end ConductorDescent.Census
