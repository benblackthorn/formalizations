module

public import BHT11DirectLines

public section

noncomputable section
namespace BHT11Direct.Sectors
open scoped Classical

variable {q p r : ℕ}

/-- All frequencies, including zero and nonunits.  Last two entries are s,k. -/
abbrev Cell (q p r : ℕ) :=
  (ZMod q × ZMod q) × (Word p r × Word p r) × (ZMod q × ZMod q)

/-- Keep the frequencies fixed and advance the outer sites by `b/u` and `a/u`. -/
@[expose] def go (u : (ZMod q)ˣ) (P : Cell q p r) : Cell q p r :=
  (P.1,P.2.1,P.2.2.1 + P.1.2 * (↑(u⁻¹) : ZMod q),
    P.2.2.2 + P.1.1 * (↑(u⁻¹) : ZMod q))

/-- Transport multiplier combining the clock character with the exceptional rectangle phase. -/
@[expose] def ratio (ζ η : ℂ) (ρ : ZMod q →+* ZMod p) (u : (ZMod q)ˣ) (P : Cell q p r) : ℂ :=
  let s := P.2.2.1
  let k := P.2.2.2
  let s' := (go u P).2.2.1
  let k' := (go u P).2.2.2
  phase η (-(ρ (↑(u⁻¹) : ZMod q) * dot P.2.1.1 P.2.1.2)) *
    phase ζ ((u : ZMod q) * ((spike s k' - spike s' k') - (spike s k - spike s' k)))

/-- Frequency arrays satisfying the transport law for each selected twist. -/
@[expose] def space (ζ η : ℂ) (ρ : ZMod q →+* ZMod p) (r : ℕ) (test : (ZMod q)ˣ → Prop) :
    Submodule ℂ (Cell q p r → ℂ) where
  carrier := {Y | ∀ u, test u → ∀ P, Y P = ratio ζ η ρ u P * Y (go u P)}
  zero_mem' := by intro u _ P; change (0 : ℂ) = ratio ζ η ρ u P * 0; rw [mul_zero]
  add_mem' := by
    intro Y Z hY hZ u hu P
    change Y P + Z P = ratio ζ η ρ u P * (Y (go u P) + Z (go u P))
    rw [hY u hu P, hZ u hu P, mul_add]
  smul_mem' := by
    intro c Y hY u hu P
    change c * Y P = ratio ζ η ρ u P * (c * Y (go u P))
    rw [hY u hu P]
    ring

/-- Impose the transport law for all units of the base residue ring. -/
abbrev Joint (ζ η : ℂ) (ρ : ZMod q →+* ZMod p) (r : ℕ) :=
  space ζ η ρ r (fun _ => True)
/-- Impose the transport law only for the identity twist. -/
abbrev Single (ζ η : ℂ) (ρ : ZMod q →+* ZMod p) (r : ℕ) :=
  space ζ η ρ r (fun u => u = 1)

/-- v is the normalized nonzero line label ℓ/a and is not ±1. -/
abbrev Miss (q : ℕ) := {v : (ZMod q)ˣ // ¬ ((v : ZMod q) = 1 ∨ (v : ZMod q) = -1)}
/-- Two unit frequencies, a normalized intercept distinct from both signs and two words. -/
abbrev Label (q p r : ℕ) :=
  ((ZMod q)ˣ × (ZMod q)ˣ) × Miss q × Word p r × Word p r

/-- Recover the line intercept by multiplying its normalized value by the first frequency. -/
@[expose] def offset (j : Label q p r) : ZMod q := (j.1.1 : ZMod q) * (j.2.1.val : ZMod q)
/-- Frequency cell on the selected line at the given first outer coordinate. -/
@[expose] def slot (j : Label q p r) (s : ZMod q) : Cell q p r :=
  (((j.1.1 : ZMod q),(j.1.2 : ZMod q)),j.2.2,s,line j.1.1 j.1.2 (offset j) s)

theorem go_slot (u : (ZMod q)ˣ) (j : Label q p r) (s : ZMod q) :
    go u (slot j s) = slot j (s+jump j.1.2 u) := by
  unfold slot
  rw [line_step]; rfl

theorem go_injective (u : (ZMod q)ˣ) : Function.Injective (go (p := p) (r := r) u) := by
  let back (P : Cell q p r) : Cell q p r :=
    (P.1,P.2.1,P.2.2.1 - P.1.2 * (↑(u⁻¹) : ZMod q),
      P.2.2.2 - P.1.1 * (↑(u⁻¹) : ZMod q))
  have h (P : Cell q p r) : back (go u P) = P := by
    simp only [back,go,add_sub_cancel_right]
  intro P Q e
  exact (h P).symm.trans ((congrArg back e).trans (h Q))

theorem unit_left (a : (ZMod q)ˣ) {x y : ZMod q}
    (h : (a : ZMod q)*x = (a : ZMod q)*y) : x = y := by
  have e := congrArg (fun t : ZMod q => (↑(a⁻¹) : ZMod q) * t) h
  have inv : (↑(a⁻¹) : ZMod q) * (a : ZMod q) = 1 := by simp
  simpa only [← mul_assoc, inv, one_mul] using e

theorem same_unit {a b : (ZMod q)ˣ} (h : (a : ZMod q) = (b : ZMod q)) : a = b := by
  rcases a with ⟨x,y,hx,hy⟩
  rcases b with ⟨v,w,hv,hw⟩
  change x = v at h
  subst v
  have e : y = w := by
    calc
      _ = y * (x*w) := by rw [hv, mul_one]
      _ = _ := by rw [← mul_assoc, hy, one_mul]
  subst w
  rfl

theorem slot_injective (s : ZMod q) :
    Function.Injective (fun j : Label q p r => slot j s) := by
  rintro ⟨⟨a,b⟩,v,cd⟩ ⟨⟨e,f⟩,w,gh⟩ h
  have ea : a = e := same_unit (congrArg (fun P : Cell q p r => P.1.1) h)
  have eb : b = f := same_unit (congrArg (fun P : Cell q p r => P.1.2) h)
  have ec : cd = gh := congrArg (fun P : Cell q p r => P.2.1) h
  subst e
  subst f
  subst gh
  have hl := congrArg (fun P : Cell q p r => P.2.2.2) h
  change (a : ZMod q) * (v.val : ZMod q) + (a : ZMod q) * (↑(b⁻¹) : ZMod q) * s =
    (a : ZMod q) * (w.val : ZMod q) + (a : ZMod q) * (↑(b⁻¹) : ZMod q) * s at hl
  have vw : v = w := Subtype.ext (same_unit (unit_left a (add_right_cancel hl)))
  subst w
  rfl

theorem allowed (j : Label q p r) : ClearLine j.1.1 1 (offset j) := by
  have a : jump j.1.1 1 = (j.1.1 : ZMod q) := by simp [jump]
  have nz : (j.2.1.val : ZMod q) ≠ 0 := by
    intro h
    apply j.2.1.property
    left
    calc
      _ = (0 : ZMod q) := h
      _ = (↑(j.2.1.val⁻¹) : ZMod q) * (j.2.1.val : ZMod q) := by rw [h,mul_zero]
      _ = _ := by simp
  unfold ClearLine offset
  rw [a]
  refine ⟨?_,?_,?_⟩
  · intro e
    exact nz (unit_left j.1.1 (e.trans (mul_zero _).symm))
  · intro e
    exact j.2.1.property (Or.inl (unit_left j.1.1 (e.trans (mul_one _).symm)))
  · intro e
    apply j.2.1.property
    right
    apply unit_left j.1.1
    rw [e]
    ring

end BHT11Direct.Sectors
