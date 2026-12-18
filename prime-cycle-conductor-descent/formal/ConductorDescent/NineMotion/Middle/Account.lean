module

public import ConductorDescent.NineMotion.Middle.Catalogue

/-!
# Recognizing a listed profile

A hint consists of the catalogue index and a dilation. Verify
the size and read both values at each of the fourteen lags.
The smaller value at opposite lags was already tested against
the size of the masks.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Catalogue

open Panel

/-- The given dilation of catalogue row r has the required mass and coordinates. -/
@[expose] def oriented (t u r d : ℕ) : Prop :=
  r < 113 ∧ 0 < d ∧ d < 29 ∧ mass r = weightOf t u ∧
  ∀ i : Fin 14,
    coordinate r ((d*(i.val+1))%29) + 2 = digit u i.val + max (slope t i.val) 0 ∧
    coordinate r ((d*(28-i.val))%29) + 2 = digit u i.val + max (-slope t i.val) 0

instance (t u r d : ℕ) : Decidable (oriented t u r d) := by
  unfold oriented
  infer_instance

/-- A hint uses twelve bits. -/
@[expose] def accepts (t u c : ℕ) : Prop :=
  viable t u → oriented t u (c/29) (c%29)

instance (t u c : ℕ) : Decidable (accepts t u c) := by unfold accepts; infer_instance

theorem site_cases (x : Site) : x = 0 ∨ ∃ i : Fin 14, x = lag i ∨ x = -lag i := by
  have h : ∀ j : Fin 29, (j.val : Site) = 0 ∨
      ∃ i : Fin 14, (j.val : Site) = lag i ∨ (j.val : Site) = -lag i := by decide +kernel
  simpa only [ZMod.natCast_zmod_val] using h ⟨x.val,x.val_lt⟩

private theorem prescribed {t u r d : ℕ} {m : ℤ} {v : Weights}
    (h : Conditions m v) (hn : Normal v) (he : key v = t)
    (hu : Represents v t u) (g : oriented t u r d) : Listed m v := by
  obtain ⟨hr,hd,hh,hm,read⟩ := g
  have hd' : (d : Site) ≠ 0 := by
    intro hz
    replace hz := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hh,ZMod.val_zero] at hz
    omega
  refine ⟨r,hr,hm.trans (weight_eq h hu),d,hd',?_⟩
  funext x
  rcases site_cases x with rfl|⟨i,hi⟩
  · rw [h.at_zero,rotate,mul_zero]
    simp only [model,coordinate,ZMod.val_zero,ite_true]
  obtain ⟨ha,hb⟩ := read_pair h hn he hu i.isLt
  obtain ⟨hc,hf⟩ := read i
  rcases hi with rfl|rfl
  · rw [rotated_lag]
    omega
  rw [rotated_neg _ _ i.isLt]
  omega

theorem accept_result {t u c : ℕ} (h : accepts t u c) : resolves Listed t u := by
  intro m v hm hn he hu
  exact prescribed hm hn he hu (h (viable_of hm hn he hu))

/-- Check each unresolved entry against its 12-bit hint, starting with the low field. -/
@[expose] def assess : List (ℕ × ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | e :: es, c => decide (accepts e.2.1 e.2.2 (c%4096)) && assess es (c >>> 12)

private theorem assessed {es : List (ℕ × ℕ × ℕ)} {c : ℕ} (h : assess es c = true) :
    ∀ e ∈ es, resolves Listed e.2.1 e.2.2 := by
  induction es generalizing c with
  | nil => simp
  | cons e es ih =>
    rw [assess,Bool.and_eq_true,decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact accept_result h.1
    exact ih h.2 x mem

theorem all_answers (z : Search.Packet) (c : ℕ) (h : assess (rest z) c = true) :
    answers Listed z := assessed h

end ConductorDescent.NineMotion.Middle.Catalogue
