module

public import EvenFrame

public section

namespace AntipodalParity
open TernaryMate

variable {n : ℕ} [NeZero n]

/-- Each column contains the same unordered pair of letters, counting multiplicity. -/
@[expose] def SameParent (u a : W n) (t : ZMod n) : Prop :=
  ∀ j, (u j = a j ∧ u (j+t) = a (j+t)) ∨ (u j = a (j+t) ∧ u (j+t) = a j)

omit [NeZero n] in
private theorem chosen_letter {u a : W n} {t j r : ZMod n} (hu : SameParent u a t)
    (hr : r=j ∨ r=j+t) :
    (if u r ≠ a r then a (j+t) else a j) = u j := by
  have col := hu j
  rcases hr with h | h <;> rw [h] <;> rcases col with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> grind

/-- A separate sign at every column on both rows covers the whole fibre. -/
theorem fibre {a b : W n} (t : ZMod n) (left right : ZMod n → ℕ)
    (pick : ℕ → Bool × ZMod n)
    (hl : ∀ j, pick (left j)=(false,j) ∨ pick (left j)=(false,j+t))
    (hr : ∀ j, pick (right j)=(true,j) ∨ pick (right j)=(true,j+t))
    (hn : ∀ x, ¬ ∀ s : ZMod n,s≠0 →
      complexLag (orient a t left x) s + complexLag (orient b t right x) s = -2)
    {u v : W n} (hu : SameParent u a t) (hv : SameParent v b t) :
    ¬ ∀ s : ZMod n, s≠0 → complexLag u s + complexLag v s = -2 := by
  let x (i : ℕ) : Bool :=
    if (pick i).1 then decide (v (pick i).2 ≠ b (pick i).2)
    else decide (u (pick i).2 ≠ a (pick i).2)
  have hleft : orient a t left x = u := by
    funext j
    rcases hl j with h | h
    · simpa [orient,x,h] using chosen_letter (j:=j) (r:=j) hu (Or.inl rfl)
    · simpa [orient,x,h] using chosen_letter (j:=j) (r:=j+t) hu (Or.inr rfl)
  have hright : orient b t right x = v := by
    funext j
    rcases hr j with h | h
    · simpa [orient,x,h] using chosen_letter (j:=j) (r:=j) hv (Or.inl rfl)
    · simpa [orient,x,h] using chosen_letter (j:=j) (r:=j+t) hv (Or.inr rfl)
  simpa only [hleft,hright] using hn x

end AntipodalParity
