module

public import Order25LoopLines

/-! Compute the effect of the shift on a function placed along a line. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Loop
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Walk (translate slide translate_pair translate_zero)
open Offsets
open LegendrePairs.Order25.Lines.Orbit (mass mass_fixed)

/-- Shift both coordinates by one and subtract the new value at row zero in each fibre. -/
abbrev raw := Walk.raw (CountAct.translation 1)

theorem raw_key (d : F → W) (k : F) : raw d k = slide (d (k+1)) := by
  change slide (d (LegendrePairs.Order25.Lines.Orbit.clock pair k)) = _
  rw [CountAct.clock_add]

theorem preserves (l : Line) (d : F → W) (hd : d ∈ Gauge (path l)) :
    raw d ∈ Gauge (path l) := by
  obtain ⟨f,g,h,H⟩ := (relation _ _).mp hd
  refine (relation _ _).mpr ⟨slide f+slide g,slide g,
    fun k => h (k+1)*scale 1 (path l (k+1)),?_⟩
  intro k
  rw [raw_key,H,map_sub,map_add,map_smul,map_smul,forward_v,← mul_smul,
    add_smul,one_smul,add_comm (k • slide g),add_assoc]

/-- The simultaneous unit shift acting on phase classes along the path starting at l. -/
def turn (l : Line) : Space (path l) →ₗ[F] Space (path l) :=
  descend (path l) raw (preserves l)
/-- Phase classes fixed by the unit shift of both coordinates. -/
abbrev held (l : Line) := fixed (path l) (turn l)

theorem turn_mk (l : Line) (d : F → W) :
    turn l ((Gauge (path l)).mkQ d) = (Gauge (path l)).mkQ (raw d) :=
  descend_mk (path l) raw (preserves l) d

theorem actual (l : Line) : mass pair (path l) = Nat.card ↥(held l) :=
  mass_fixed pair (path l) raw (preserves l) (Walk.actual _)

/-- The coefficients act on anchored W, not on functions before quotienting constants. -/
@[expose]
def flux : (F → W) →ₗ[F] W where
  toFun d := translate 0 (d 0) + translate 1 (d 1) + translate 2 (d 2) +
    translate 3 (d 3) + translate 4 (d 4)
  map_add' d u := by
    simp only [Pi.add_apply,map_add]
    ac_rfl
  map_smul' a d := by simp only [Pi.smul_apply,map_smul,smul_add,RingHom.id_apply]

theorem form (d : F → W) :
    flux d = translate 0 (d 0) + translate 1 (d 1) + translate 2 (d 2) +
      translate 3 (d 3) + translate 4 (d 4) := rfl

theorem conserved (d : F → W) : flux (raw d) = flux d := by
  rw [form,form d]
  simp only [raw_key,slide,translate_pair,show (0:F)+1=1 by decide,
    show (1:F)+1=2 by decide,show (2:F)+1=3 by decide,
    show (3:F)+1=4 by decide,show (4:F)+1=0 by decide]
  ac_rfl

/-- Place the given function on fibre i and the zero function on all other fibres. -/
def dot (i : F) : W →ₗ[F] (F → W) where
  toFun w k := if k=i then w else 0
  map_add' w u := by
    funext k
    change (if k=i then w+u else 0) =
      (if k=i then w else 0)+(if k=i then u else 0)
    by_cases h : k=i
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h,add_zero]
  map_smul' a w := by
    funext k
    change (if k=i then a • w else 0) = a • (if k=i then w else 0)
    by_cases h : k=i
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h,smul_zero]

theorem at_dot (i k : F) (w : W) : dot i w k = if k=i then w else 0 := by rfl

theorem at_zero (w : W) : flux (dot 0 w) = w := by
  rw [form]
  simp only [at_dot,ite_true,ite_eq_right (by decide : (1:F) ≠ 0),
    ite_eq_right (by decide : (2:F) ≠ 0),ite_eq_right (by decide : (3:F) ≠ 0),
    ite_eq_right (by decide : (4:F) ≠ 0),translate_zero,map_zero,add_zero]

theorem spin_dot (k : F) (w : W) : raw (dot (k+1) w) = dot k (slide w) := by
  funext j
  rw [raw_key,at_dot,at_dot]
  by_cases h : j=k
  · rw [h,ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right (fun e : j+1=k+1 => h (add_right_cancel e)),ite_eq_right h,map_zero]

end Order25.RowIncidence.Geometry.Loop
