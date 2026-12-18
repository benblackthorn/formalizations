module

public import ConductorDescent.Further.AtFortyFour.Projection.Alternatives

/-!
# The exponents read modulo nine

On each fibre, the translate origin gives the moving exponent
and a site outside the translate gives zero. Paired fibres have
the same two distinguished positions.
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift

/-- The projected second digits obey the paired or uniform rule for this layout. -/
abbrev Lifted (k : Bool) (p : Case) (h : Board) :=
  if twins k p then Paired k p h else Uniform (marks p) h

/-- The origin of the six-set translate on fibre `c`. -/
@[expose]
def origin (p : Case) (c : I) : J := offset (shifts p c)

/-- A base position two steps beyond the origin of the six-set translate. -/
@[expose]
def gap (p : Case) (c : I) : J := origin p c + 2

/-- The moving exponents modulo nine read at the four fibre anchors. -/
@[expose]
def tops (p : Case) (h : Board) : Heights := levels p (fun c => h (anchor p c))

private theorem reading (x : ℕ) : (x : Nine) = tag x (nextDigit x) := by
  have all : ∀ a : Fin 9, (a.val : Nine) = tag a.val (nextDigit a.val) := by decide
  have z := all ⟨x%9,Nat.mod_lt _ (by decide)⟩
  simpa only [first_mod, next_mod, ZMod.natCast_mod] using z

theorem origin_eq (p : Case) (c : I) : marks p (c,origin p c) = signs p c := by
  revert p c
  decide +kernel

theorem gap_eq (p : Case) (c : I) : marks p (c,gap p c) = 0 := by
  revert p c
  decide +kernel

theorem tag_active (p : Case) (h : Board) (c : I) : active (tops p h c) :=
  (by decide +kernel : ∀ (q : Case) (i : I) (b : ZMod 3), active (tag (signs q i) b))
    p c (h (anchor p c))

theorem top_ne (p : Case) (h : Board) (c : I) : tops p h c ≠ 0 :=
  Ne.symm (by simpa using of_active (tag_active p h c) 0 (dvd_zero 3))

variable {G : Type*} [Fintype G] [CommGroup G] {k : Bool} {n : ℕ}
variable {H : Higher 3 n G} {f : Chart k G} {p : Case}

theorem at_site (fst : first H f = marks p) (c : I) (j : J) :
    (code H f c j : Nine) = tag (marks p (c,j)) (second H f (c,j)) := by
  rw [← fst]
  exact reading _

theorem at_origin (fst : first H f = marks p) (c : I) :
    (code H f c (origin p c) : Nine) = tops p (second H f) c := by
  rw [at_site fst, origin_eq]
  rfl

theorem at_gap (fst : first H f = marks p) (lifted : Lifted k p (second H f)) (c : I) :
    (code H f c (gap p c) : Nine) = 0 := by
  rw [at_site fst, gap_eq]
  have z : second H f (c,gap p c) = 0 := by
    unfold Lifted at lifted
    split at lifted
    · exact ((ite_eq_left (gap_eq p c)) ▸ lifted (c,gap p c)).1
    obtain ⟨a,ha⟩ := lifted
    rw [ha, ite_eq_left (gap_eq p c)]
  rw [z]
  rfl

theorem at_any (fst : first H f = marks p) (lifted : Lifted k p (second H f)) :
    ∀ c j, possible k (step k p) (tops p (second H f)) c (code H f c j) := by
  intro c j
  rw [at_site fst]
  by_cases z : marks p (c,j) = 0
  · left
    rw [z]
    unfold Lifted at lifted
    split at lifted
    · have e := lifted (c,j)
      rw [ite_eq_left z] at e
      rw [e.1]
      rfl
    obtain ⟨a,ha⟩ := lifted
    rw [ha, ite_eq_left z]
    rfl
  have mark : marks p (c,j) = signs p c := by
    unfold marks pattern digits at z ⊢
    split
    · rfl
    next e => exact (z (ite_eq_right e)).elim
  rw [mark]
  right
  unfold Lifted at lifted
  split at lifted
  · next tw =>
    have e := lifted (c,j)
    rw [ite_eq_right z] at e
    rcases e with e|e
    · left
      rw [e.1]
      rfl
    right
    have same : signs p c = signs p (plus k c (step k p)) ∧
        mate k (anchor p c) = anchor p (plus k c (step k p)) :=
      (by decide +kernel : ∀ (l : Bool) (q : Case), twins l q = true → ∀ i,
        signs q i = signs q (plus l i (step l q)) ∧
        mate l (anchor q i) = anchor q (plus l i (step l q))) k p tw c
    rw [e.1, same.1, same.2]
    rfl
  obtain ⟨a,ha⟩ := lifted
  have nonzero : marks p (anchor p c) ≠ 0 := by
    change marks p (c,origin p c) ≠ 0
    rw [origin_eq, ← mark]
    exact z
  left
  unfold tops levels
  simp only [ha, ite_eq_right z, ite_eq_right nonzero]
  rfl

end Lift

end ConductorDescent.FortyFour
