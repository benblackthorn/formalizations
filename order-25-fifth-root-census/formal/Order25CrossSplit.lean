module

public import Order25TameRow
public import Order25ShiftJordan
import Order25CrossLines

/-! Split simultaneous fixity into two tests using powers of a single transformation. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Cross
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Offsets TameRow

/-- Every fibre carries the normalized direction at zero. -/
@[expose]
def Flat (L : Labels) : Prop := ∀ k, L k = L 0

variable {L : Labels}

theorem key_preserves (c : Flat L) (e : F) (d : F → W) (h : d ∈ Gauge L) :
    Shift.pull e d ∈ Gauge L := by
  have u : L = Shift.Station (L 0) := funext c
  rw [u] at h ⊢
  exact Shift.preserved (L 0) e d h

/-- The linear map on phase classes induced by translating the fibre coordinate by e. -/
def key (c : Flat L) (e : F) : Space L →ₗ[F] Space L :=
  descend L (Shift.pull e) (key_preserves c e)

theorem key_mk (c : Flat L) (e : F) (d : F → W) :
    key c e ((Gauge L).mkQ d) = (Gauge L).mkQ (Shift.pull e d) :=
  descend_mk L (Shift.pull e) (key_preserves c e) d

theorem key_add (c : Flat L) (e f : F) (x : Space L) :
    key c e (key c f x) = key c (e+f) x := by
  obtain ⟨d,rfl⟩ := (Gauge L).mkQ_surjective x
  rw [key_mk,key_mk,key_mk]
  apply congrArg (Gauge L).mkQ
  funext k
  change d (k+e+f) = d (k+(e+f))
  rw [add_assoc]

theorem key_generate (c : Flat L) (e : F) (he : e ≠ 0) (x : Space L)
    (h : key c e x = x) (j : F) : key c j x = x := by
  have addStep (a : F) (ha : key c a x = x) : key c (a+e) x = x := by
    rw [← key_add,h,ha]
  have span : ∀ e j : F, e ≠ 0 → j=e ∨ j=e+e ∨ j=e+e+e ∨
      j=e+e+e+e ∨ j=e+e+e+e+e := by decide
  have b := addStep e h
  have d := addStep (e+e) b
  have f := addStep (e+e+e) d
  have g := addStep (e+e+e+e) f
  rcases span e j he with t|t|t|t|t
  · rw [t,h]
  · rw [t,b]
  · rw [t,d]
  · rw [t,f]
  · rw [t,g]

variable {A : Type} [AddCommGroup A] [Module F A]
variable (S : Frame L A) (c : Flat L) (e : F)

/-- Shift the fibre argument by e and then apply the row operator to each anchored function. -/
@[expose]
def raw : (F → W) →ₗ[F] (F → W) := (actRows S).comp (Shift.pull e)

theorem preserves (c : Flat L) (e : F) (d : F → W) (h : d ∈ Gauge L) :
    raw S e d ∈ Gauge L := allowed S _ (key_preserves c e d h)

/-- The simultaneous action on phase classes of the row operator and translation of the fibres. -/
@[expose]
def turn : Space L →ₗ[F] Space L := descend L (raw S e) (preserves S c e)

theorem turn_mk (d : F → W) :
    turn S c e ((Gauge L).mkQ d) = (Gauge L).mkQ (raw S e d) :=
  descend_mk L (raw S e) (preserves S c e) d

theorem commute (x : Space L) :
    turn S c e x = key c e (actor S x) := by
  obtain ⟨d,rfl⟩ := (Gauge L).mkQ_surjective x
  unfold actor
  rw [turn_mk,descend_mk,key_mk]; rfl

/-- Applying the row operator four times restores every anchored function. -/
@[expose]
def Fourth : Prop := ∀ w, S.R (S.R (S.R (S.R w))) = w

theorem fifth (hr : Fourth S) (x : Space L) :
    turn S c e (turn S c e (turn S c e (turn S c e (turn S c e x)))) = actor S x := by
  obtain ⟨d,rfl⟩ := (Gauge L).mkQ_surjective x
  unfold actor
  rw [turn_mk,turn_mk,turn_mk,turn_mk,turn_mk,descend_mk]
  apply congrArg (Gauge L).mkQ
  funext k
  change S.R (S.R (S.R (S.R (S.R (d (k+e+e+e+e+e)))))) = S.R (d k)
  rw [lap,hr (d k)]

/-- The subspace of phase classes fixed by the combined row and fibre actions. -/
abbrev Held := fixed L (turn S c e)

/-- Split this one simultaneous actor by taking its own fifth power.
The reverse implication only uses commutation and key generation. -/
theorem split_iff (hr : Fourth S) (he : e ≠ 0) (x : Space L) :
    x ∈ Held S c e ↔ actor S x = x ∧ key c 1 x = x := by
  change turn S c e x = x ↔ _
  constructor
  · intro h
    have r : actor S x = x := by rw [← fifth S c e hr,h,h,h,h,h]
    rw [commute,r] at h
    exact ⟨r,key_generate c e he x h 1⟩
  · rintro ⟨r,k⟩
    rw [commute,r]
    exact key_generate c 1 one_ne_zero x k e

end Order25.RowIncidence.Geometry.Cross
