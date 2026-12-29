module

public import RFT41LogIdeal

public section

/- Delete exactly the coordinate a with X_a=1. Retain every inverse slot, including that of the
marked time row. -/

open scoped BigOperators
namespace CyclicLocalizationFragment.LogChart
noncomputable section

variable {I L R A B : Type*} [Fintype I] [Fintype L] [DecidableEq I]
  [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- Input indices other than the fixed coordinate. -/
abbrev Rest (a : I) := {i : I // i ≠ a}

/-- Include the retained coordinates and all inverse labels into the full index set. -/
@[expose] def embed (a : I) : Rest a ⊕ L → I ⊕ L := Sum.elim (fun i => .inl i.val) Sum.inr

/-- Assignment restricted to the retained slots. -/
@[expose] def trim (a : I) (u : Slots I L A) : Slots (Rest a) L A := u ∘ embed a

/-- Restore the omitted coordinate by inserting one. -/
@[expose] def plug (a : I) (u : Slots (Rest a) L A) : Slots I L A
  | .inl i => if h : i = a then 1 else u (.inl ⟨i,h⟩)
  | .inr l => u (.inr l)

omit [Fintype I] [Fintype L] in
theorem trim_plug (a : I) (u : Slots (Rest a) L A) : trim a (plug a u) = u := by
  funext j
  cases j with
  | inl i =>
    change plug a u (.inl i.val) = _
    rw [plug,dite_eq_right i.property]
  | inr l => rfl

omit [Fintype I] [Fintype L] in
theorem plug_trim (a : I) (u : Slots I L A) (h : X u a = 1) :
    plug a (trim a u) = u := by
  funext j
  cases j with
  | inl i =>
    by_cases hi : i = a
    · subst i
      rw [plug,dite_eq_left rfl]
      exact h.symm
    · rw [plug,dite_eq_right hi]; rfl
  | inr l => rfl

omit [Fintype I] [Fintype L] in
theorem plug_map (a : I) (φ : A →ₐ[R] B) (u : Slots (Rest a) L A) :
    φ ∘ plug a u = plug a (φ ∘ u) := by
  funext j
  cases j with
  | inl i => by_cases hi : i = a <;> simp [plug,hi]
  | inr l => rfl

variable (F : Frame R I L) (p : L) (a : I)

/-- The marked row is the coordinate functional at the chosen index. -/
@[expose] def timeRow : Prop := ∀ i, F.row p i = if a = i then 1 else 0

omit [Fintype L] in
theorem read_time (hp : timeRow F p a) (x : I → A) : form F x p = x a := by
  rw [form,Finset.sum_eq_single a]
  · rw [hp a,ite_eq_left rfl,map_one,one_mul]
  · intro i _ ne
    rw [hp i,ite_eq_right (Ne.symm ne),map_zero,zero_mul]
  · simp

omit [Fintype I] [Fintype L] in
theorem at_a (u : Slots (Rest a) L A) : X (plug a u) a = 1 := by
  rw [X,plug,dite_eq_left rfl]

/-- Exactly |L| inverse equations, |I|-1 directional equations,
    no equation on a newly introduced constant variable. -/
@[expose] def reduced (u : Slots (Rest a) L A) : L ⊕ Rest a → A :=
  Sum.elim (fun l => form F (X (plug a u)) l * Y (plug a u) l - 1)
    (fun i => coeff F (plug a u) i.val)

theorem reduced_iff (hp : timeRow F p a) (b : balanced F)
    (u : Slots (Rest a) L A) :
    (∀ k, reduced F a u k = 0) ↔ solves F p (plug a u) := by
  constructor
  · intro z
    have op : onOpen F p (plug a u) :=
      ⟨(read_time F p a hp _).trans (at_a a u),
       fun l => sub_eq_zero.mp (z (.inl l))⟩
    have off (i : I) (h : i ≠ a) : coeff F (plug a u) i = 0 :=
      z (.inr ⟨i,h⟩)
    refine ⟨op,?_⟩
    intro i
    by_cases h : i = a
    · subst i
      have e := euler F b op
      rw [Finset.sum_eq_single a] at e
      · rwa [at_a,mul_one] at e
      · intro j _ hj
        rw [off j hj,zero_mul]
      · simp
    · exact off i h
  · rintro ⟨op,h⟩ (l|i)
    · exact sub_eq_zero.mpr (op.2 l)
    · exact h i.val

theorem map_reduced (φ : A →ₐ[R] B) (u : Slots (Rest a) L A) (k : L ⊕ Rest a) :
    φ (reduced F a u k) = reduced F a (φ ∘ u) k := by
  cases k with
  | inl l =>
    change φ (form F (X (plug a u)) l * Y (plug a u) l - 1) =
      form F (X (plug a (φ ∘ u))) l * Y (plug a (φ ∘ u)) l - 1
    rw [← plug_map,map_sub,map_one,map_mul,map_form]; rfl
  | inr i =>
    change φ (coeff F (plug a u) i.val) = coeff F (plug a (φ ∘ u)) i.val
    rw [map_coeff,plug_map]

end
end CyclicLocalizationFragment.LogChart
