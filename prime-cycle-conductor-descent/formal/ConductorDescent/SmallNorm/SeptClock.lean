module

public import ConductorDescent.SmallNorm.SeptCoordinates
public import ConductorDescent.SmallNorm.FibreClock

/-!
# The finite changes of clock

The four cyclic changes and the twenty dihedral changes preserve
the multiplication table. They are closed under composition and
inversion and preserve the two sets of nonidentity lags.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

universe u

variable {G : Type u} {e : Fin 10 ≃ G} {d : Bool}

/-- Index of one of four cyclic or twenty dihedral changes of clock. -/
abbrev Action (d : Bool) := Fin (actions d)

/-- The original choice of generator and involution. -/
@[expose]
def start (d : Bool) : Action d := ⟨0, by cases d <;> decide⟩

/-- The induced permutation of all ten sites. -/
@[expose]
def site (g : Action d) (i : Fin 10) : Fin 10 :=
  ⟨timeIndex d g i, by unfold timeIndex; omega⟩

/-- The induced permutation of the nine nonidentity lags. -/
@[expose]
def lag (g : Action d) (i : Fin 9) : Fin 9 :=
  ⟨timeIndex d g (i.val + 1) - 1, by unfold timeIndex; omega⟩

theorem site_zero (g : Action d) : site g 0 = 0 :=
  (by decide +kernel : ∀ d, ∀ g : Action d, site g 0 = 0) d g

private theorem mul (g : Action d) (i j : Fin 10) :
    site g (move d i j) = move d (site g i) (site g j) :=
  (by decide +kernel : ∀ d, ∀ g : Action d, ∀ i j,
    site g (move d i j) = move d (site g i) (site g j)) d g i j

theorem site_injective (g : Action d) : Function.Injective (site g) := by
  intro i j
  exact (by decide +kernel : ∀ d, ∀ g : Action d, ∀ i j,
    site g i = site g j → i = j) d g i j

theorem lag_succ (g : Action d) (i : Fin 9) : (lag g i).succ = site g i.succ :=
  (by decide +kernel : ∀ d, ∀ g : Action d, ∀ i, (lag g i).succ = site g i.succ) d g i

theorem lag_band (g : Action d) (i : Fin 9) : (lag g i).val < 4 ↔ i.val < 4 :=
  (by decide +kernel : ∀ d, ∀ g : Action d, ∀ i, (lag g i).val < 4 ↔ i.val < 4) d g i

/-- Change the generator and, in dihedral time, the reflection used to number the group. -/
@[expose]
noncomputable def clockAt (e : Fin 10 ≃ G) (g : Action d) : Fin 10 ≃ G :=
  (Equiv.ofBijective _ (Fintype.bijective_iff_injective_and_card _ |>.mpr
    ⟨site_injective g, rfl⟩)).trans e

theorem changed [Group G] (h : Clock d e) (g : Action d) : Clock d (clockAt e g) := by
  constructor
  · change e (site g 0) = 1
    rw [site_zero, h.one]
  intro i j
  change e (site g (move d i j)) = e (site g i) * e (site g j)
  rw [mul, h.mul]

theorem unchanged (e : Fin 10 ≃ G) (d : Bool) : clockAt e (start d) = e := by
  ext i
  exact congrArg e ((by decide +kernel : ∀ d i, site (start d) i = i) d i)

theorem compose (e : Fin 10 ≃ G) (g h : Action d) :
    ∃ r : Action d, clockAt (clockAt e g) h = clockAt e r := by
  obtain ⟨r, hr⟩ := (by decide +kernel : ∀ d, ∀ g h : Action d, ∃ r : Action d,
    ∀ i, site g (site h i) = site r i) d g h
  exact ⟨r, Equiv.ext fun i => congrArg e (hr i)⟩

theorem undo (e : Fin 10 ≃ G) (g : Action d) :
    ∃ r : Action d, clockAt (clockAt e g) r = e := by
  obtain ⟨r, hr⟩ := (by decide +kernel : ∀ d, ∀ g : Action d, ∃ r : Action d,
    ∀ i, site g (site r i) = i) d g
  exact ⟨r, Equiv.ext fun i => congrArg e (hr i)⟩

theorem align_clocks (e : Fin 10 ≃ G) (g h a : Action d) :
    ∃ b : Action d, clockAt (clockAt e g) a = clockAt (clockAt e h) b := by
  obtain ⟨v, hv⟩ := undo e h
  obtain ⟨r, hr⟩ := compose e g a
  obtain ⟨b, hb⟩ := compose (clockAt e h) v r
  rw [hv] at hb
  exact ⟨b, hr.trans hb⟩

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
