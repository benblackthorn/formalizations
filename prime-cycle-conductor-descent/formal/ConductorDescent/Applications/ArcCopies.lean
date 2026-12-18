module

public import ConductorDescent.Applications.ArcAlignment

/-!
# Two flags and one rotation index

When the second flag changes, translation alone cannot fix
the chosen representative. When reflection is allowed, neither
reflected copy can fix it. This makes the multiplicity exact.
-/

public section

namespace ConductorDescent.Pentagon.Parity

/-- Parameters for a rotated copy of one representative. -/
abbrev Choice := ℕ × Bool × Bool

/-- Allowed rotation indices and flags. -/
@[expose]
def options (x : ℕ) : Finset Choice :=
  Finset.range (span (read x)) ×ˢ
    ((if wide (read x) then Finset.univ else {false}) ×ˢ Finset.univ)

/-- The raw row belonging to one choice. -/
@[expose]
def copy (x : ℕ) (p : Choice) := image p.1 p.2.1 p.2.2 (read x)

theorem options_card (x : ℕ) : (options x).card = mass x := by
  rw [options, mass]
  cases wide (read x) <;> simp [Finset.card_product, Nat.mul_comm]

variable {F : Row} {x y : ℕ} {p q : Choice}

/-- Bounds on the two parameters with restricted domains. -/
structure Valid (x : ℕ) (p : Choice) : Prop where
  ahead : p.1 < span (read x)
  possible : p.2.1 = true → wide (read x) = true

theorem allowed (hp : p ∈ options x) : Valid x p := by
  simp only [options, Finset.mem_product, Finset.mem_range] at hp
  refine ⟨hp.1, fun h => ?_⟩
  by_contra hn
  simp [hn,h] at hp

private theorem least (hf : Leader F) (u t : Bool) : number F ≤ number (shift u t F) := by
  cases u <;> cases t
  · simp [shift, roll_zero]
  · exact hf.forward.le
  · simpa only [shift, Bool.toNat_false, ite_true, roll_zero] using hf.inverse
  exact hf.other

private theorem flags (hf : Leader F) {u t v w : Bool}
    (h₁ : u = true → wide F = true) (h₂ : v = true → wide F = true)
    (he : shift u t F = shift v w F) : u = v ∧ t = w := by
  have hh : number F = number (shift (u ^^ v) (t ^^ w) F) := by
    rw [← shift_both, ← he, shift_twice]
  by_cases huv : u = v
  · subst v
    refine ⟨rfl, ?_⟩
    by_contra hn
    have htw : (t ^^ w) = true := by cases t <;> cases w <;> simp_all
    rw [htw, Bool.xor_self] at hh
    exact hf.forward.ne hh
  have h : wide F = true :=
    if hu : u = true then h₁ hu else h₂ (by cases u <;> cases v <;> simp_all)
  rw [wide, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  rw [show (u ^^ v) = true by cases u <;> cases v <;> simp_all] at hh
  cases htw : (t ^^ w) <;> rw [htw] at hh
  · simp only [shift, Bool.toNat_false, roll_zero, ite_true] at hh
    exact (h.1.ne hh).elim
  exact (h.2.ne hh).elim

theorem independent (hx : Admits x) (hy : Admits y) (hp' : Valid x p)
    (hq' : Valid y q) (he : copy x p = copy y q) : x = y ∧ p = q := by
  have ha : p.1 = q.1 := by
    apply aligned hx.2 hy.2 hp'.1 hq'.1
      (u := p.2.1) (t := p.2.2) (v := q.2.1) (w := q.2.2)
    exact fun i => congrArg (fun R => lower (spin i R)) he
  simp only [copy, image, ha] at he
  have hi := spin_injective q.1 he
  have le (u t v w : Bool) {F G : Row} (hg : Leader G)
      (h : shift u t F = shift v w G) : number G ≤ number F := by
    have hn := least hg (u ^^ v) (t ^^ w)
    rwa [← shift_both, ← h, shift_twice] at hn
  have heq := Nat.le_antisymm (le _ _ _ _ hx.2 hi.symm) (le _ _ _ _ hy.2 hi)
  rw [read_number hx.1, read_number hy.1] at heq
  subst y
  obtain ⟨hu,ht⟩ := flags hx.2 hp'.2 hq'.2 hi
  exact ⟨rfl, Prod.ext ha (Prod.ext hu ht)⟩

end ConductorDescent.Pentagon.Parity
