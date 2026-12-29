module

public import Order25LabelsGuard

public section

/- Recognize translation in the projective row space. This equivalence does not require the
Hadamard identity. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer

/-- An exponent word with one value at each of the 25 sites. -/
abbrev Vec := Site → Five

/-- Projective row space: two exponent rows differ by a constant. -/
@[expose]
def modC : Setoid Vec where
  r x y := ∃ c : Five, ∀ j, x j = y j + c
  iseqv := by
    constructor
    · intro x
      exact ⟨0, fun j => (add_zero (x j)).symm⟩
    · intro x y h
      obtain ⟨c,e⟩ := h
      refine ⟨-c, ?_⟩
      intro j
      rw [e j]
      ring
    · intro x y z h k
      obtain ⟨c,e⟩ := h
      obtain ⟨d,f⟩ := k
      refine ⟨d+c, ?_⟩
      intro j
      rw [e j, f j, add_assoc]

/-- Exponent words modulo the subspace of constant words. -/
abbrev Space := Quotient modC
/-- The projective class of a word modulo constants. -/
abbrev cls (x : Vec) : Space := Quotient.mk modC x
/-- The all-zero word represents the trivial projective translation. -/
def nullVec : Vec := fun _ => 0
/-- Add the translation word v coordinatewise to row i. -/
@[expose]
def moved (A : Table) (v : Vec) (i : Site) : Vec := fun j => A i j + v j

/-- Pointwise equality of the translated image and original image in Space.
    A nonzero constant shift is deliberately insufficient. -/
@[expose]
def HasTranslation (A : Table) : Prop :=
  ∃ v : Vec, cls v ≠ cls nullVec ∧ ∀ z : Space,
    (∃ i, cls (moved A v i) = z) ↔ ∃ k, cls (A k) = z

/-- The rectangular difference that makes row a and column d zero. -/
@[expose]
def N (A : Table) (a d i j : Site) : Five :=
  (A i j - A i d) - (A a j - A a d)

/-- Adding normalized row b sends every normalized row to another normalized row. -/
@[expose]
def Carries (A : Table) (a d b : Site) : Prop :=
  ∀ i, ∃ k, ∀ j, N A a d k j = N A a d i j + N A a d b j

/-- Some nonzero dephased row translates the normalized row set into itself. -/
@[expose]
def Chart (A : Table) (a d : Site) : Prop :=
  ∃ b, (¬ ∀ j, N A a d b j = 0) ∧ Carries A a d b

theorem class_at (x y : Vec) (d : Site) :
    cls x = cls y ↔ ∀ j, x j - x d = y j - y d := by
  constructor
  · intro h
    have hc : ∃ c : Five, ∀ j, x j = y j + c := Quotient.exact h
    obtain ⟨c,e⟩ := hc
    intro j
    rw [e j, e d]
    ring
  · intro h
    apply Quotient.sound
    refine ⟨x d - y d, ?_⟩
    intro j
    calc
      x j = (x j - x d) + x d := by ring
      _ = _ := by rw [h j]; ring

theorem class_zero (v : Vec) (d : Site) :
    cls v = cls nullVec ↔ ∀ j, v j - v d = 0 := by
  rw [class_at v nullVec d]
  simp only [nullVec, sub_self]

theorem row_step (A : Table) (v : Vec) (a d i k : Site) :
    cls (moved A v i) = cls (A k) ↔
      ∀ j, N A a d k j = N A a d i j + (v j - v d) := by
  rw [class_at _ _ d]
  constructor
  · intro h j
    unfold N
    rw [← h j]
    unfold moved
    ring
  · intro h j
    calc
      _ = (N A a d i j + (v j - v d)) + (A a j - A a d) := by
        unfold N moved
        ring
      _ = _ := by rw [← h j]; unfold N; ring

theorem recognize (A : Table) (a d : Site) :
    HasTranslation A ↔ Chart A a d := by
  constructor
  · intro h
    obtain ⟨v,nz,stable⟩ := h
    have step (i : Site) :
        ∃ k, ∀ j, N A a d k j = N A a d i j + (v j - v d) := by
      obtain ⟨k,e⟩ := (stable (cls (moved A v i))).mp ⟨i,rfl⟩
      exact ⟨k, (row_step A v a d i k).mp e.symm⟩
    obtain ⟨b,hb⟩ := step a
    have ev (j : Site) : N A a d b j = v j - v d := by
      rw [hb j]
      simp only [N, sub_self, zero_add]
    refine ⟨b, ?_, ?_⟩
    · intro z
      exact nz ((class_zero v d).mpr (fun j => (ev j).symm.trans (z j)))
    · intro i
      obtain ⟨k,ek⟩ := step i
      exact ⟨k, fun j => by rw [ek j, ev j]⟩
  · intro h
    obtain ⟨b,nz,step⟩ := h
    let v : Vec := N A a d b
    have ev (j : Site) : v j - v d = N A a d b j := by
      simp only [v, N, sub_self, sub_zero]
    refine ⟨v, ?_, ?_⟩
    · intro same
      have zero := (class_zero v d).mp same
      exact nz (fun j => (ev j).symm.trans (zero j))
    · intro z
      constructor
      · intro src
        obtain ⟨i,hi⟩ := src
        obtain ⟨k,ek⟩ := step i
        have read := (row_step A v a d i k).mpr (fun j => by rw [ev j]; exact ek j)
        exact ⟨k, read.symm.trans hi⟩
      · intro dst
        obtain ⟨k,hk⟩ := dst
        obtain ⟨i₁,h₁⟩ := step k
        obtain ⟨i₂,h₂⟩ := step i₁
        obtain ⟨i₃,h₃⟩ := step i₂
        obtain ⟨i₄,h₄⟩ := step i₃
        refine ⟨i₄, Eq.trans ((row_step A v a d i₄ k).mpr ?_) hk⟩
        intro j
        rw [h₄ j, h₃ j, h₂ j, h₁ j, ev j]
        have five : ∀ x : Five, x+x+x+x+x = 0 := by decide
        calc
          _ = N A a d k j + (v j + v j + v j + v j + v j) := by
            rw [five, add_zero]
          _ = _ := by unfold v; ring

/-- Only for this simplification of the marker must the projective rows
    be distinct. No such input occurs in recognize. -/
theorem distinct_chart (A : Table) (a d : Site)
    (sep : Function.Injective (fun i => cls (A i))) :
    Chart A a d ↔ ∃ b, b ≠ a ∧ Carries A a d b := by
  constructor
  · intro h
    obtain ⟨b,nz,step⟩ := h
    refine ⟨b, ?_, step⟩
    intro eq
    subst b
    exact nz (fun j => sub_self _)
  · intro h
    obtain ⟨b,ne,step⟩ := h
    refine ⟨b, ?_, step⟩
    intro z
    exact ne (sep ((class_at (A b) (A a) d).mpr (fun j => sub_eq_zero.mp (z j))))

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer
