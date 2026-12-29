module

public import Order25LoopGauge

/-! Represent every coinvariant class on fibre zero and characterize when the class vanishes.
-/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Loop
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Offsets
open Walk (translate translate_pair translate_zero slide)

variable (l : Line)

/-- Subtract a phase class from its image under the simultaneous unit shift. -/
@[expose]
def delta : Space (path l) →ₗ[F] Space (path l) := turn l - LinearMap.id

/-- Differences between shifted and original classes along the given path of directions. -/
abbrev Diff := LinearMap.range (delta l)
/-- Identify each phase class with its simultaneous shift to form the coinvariants. -/
abbrev Bucket := (Space (path l)) ⧸ Diff l

/-- Take anchored offsets modulo gauge changes and differences under the simultaneous shift. -/
def send : (F → W) →ₗ[F] Bucket l :=
  (Diff l).mkQ.comp (Gauge (path l)).mkQ

/-- Extend the function by zero outside fibre zero and take its coinvariant class. -/
def initial : W →ₗ[F] Bucket l := (send l).comp (dot 0)

theorem kill (d : F → W) (hd : d ∈ Gauge (path l)) : send l d = 0 := by
  have e : (Gauge (path l)).mkQ d = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hd
  change (Diff l).mkQ ((Gauge (path l)).mkQ d) = 0
  rw [e,map_zero]

private theorem out_eq (x y : Space (path l)) :
    (Diff l).mkQ x = (Diff l).mkQ y ↔ x-y ∈ Diff l := by
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]

theorem ignore_turn (d : F → W) : send l (raw d) = send l d := by
  change (Diff l).mkQ ((Gauge (path l)).mkQ (raw d)) =
    (Diff l).mkQ ((Gauge (path l)).mkQ d)
  rw [out_eq]
  exact LinearMap.mem_range.mpr ⟨(Gauge (path l)).mkQ d,
    congrArg (fun x => x-(Gauge (path l)).mkQ d) (turn_mk l d)⟩

theorem carry (k : F) (w : W) : send l (dot k w) = initial l (translate k w) := by
  refine Walk.around (fun i => ∀ u : W, send l (dot i u) = initial l (translate i u))
    ?_ ?_ k w
  · intro u
    rw [translate_zero]; rfl
  · intro i ih u
    rw [← ignore_turn l (dot (i+1) u),spin_dot,ih,slide,translate_pair]

theorem five_dots (d : F → W) :
    d = dot 0 (d 0) + dot 1 (d 1) + dot 2 (d 2) + dot 3 (d 3) + dot 4 (d 4) := by
  funext k
  have points : ∀ i : F, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases points k with h|h|h|h|h <;> subst k <;>
    simp only [Pi.add_apply,at_dot,ite_true,zero_add,add_zero,
      ite_eq_right (by decide : (0:F) ≠ 1),
      ite_eq_right (by decide : (0:F) ≠ 2),
      ite_eq_right (by decide : (0:F) ≠ 3),
      ite_eq_right (by decide : (0:F) ≠ 4),
      ite_eq_right (by decide : (1:F) ≠ 0),
      ite_eq_right (by decide : (1:F) ≠ 2),
      ite_eq_right (by decide : (1:F) ≠ 3),
      ite_eq_right (by decide : (1:F) ≠ 4),
      ite_eq_right (by decide : (2:F) ≠ 0),
      ite_eq_right (by decide : (2:F) ≠ 1),
      ite_eq_right (by decide : (2:F) ≠ 3),
      ite_eq_right (by decide : (2:F) ≠ 4),
      ite_eq_right (by decide : (3:F) ≠ 0),
      ite_eq_right (by decide : (3:F) ≠ 1),
      ite_eq_right (by decide : (3:F) ≠ 2),
      ite_eq_right (by decide : (3:F) ≠ 4),
      ite_eq_right (by decide : (4:F) ≠ 0),
      ite_eq_right (by decide : (4:F) ≠ 1),
      ite_eq_right (by decide : (4:F) ≠ 2),
      ite_eq_right (by decide : (4:F) ≠ 3)]

theorem flatten (d : F → W) : send l d = initial l (flux d) := by
  calc
    _ = send l (dot 0 (d 0) + dot 1 (d 1) + dot 2 (d 2) + dot 3 (d 3) +
        dot 4 (d 4)) := congrArg (send l) (five_dots d)
    _ = _ := by simp only [map_add,carry,form]

theorem onto : Function.Surjective (initial l) := by
  intro y
  obtain ⟨x,rfl⟩ := (Diff l).mkQ_surjective y
  obtain ⟨d,rfl⟩ := (Gauge (path l)).mkQ_surjective x
  exact ⟨flux d,(flatten l d).symm⟩

theorem vanishes (w : W) : initial l w = 0 ↔ w ∈ Plane l := by
  constructor
  · intro hw
    change (Diff l).mkQ ((Gauge (path l)).mkQ (dot 0 w)) = 0 at hw
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hw
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp hw
    obtain ⟨d,rfl⟩ := (Gauge (path l)).mkQ_surjective x
    change turn l ((Gauge (path l)).mkQ d) - (Gauge (path l)).mkQ d =
      (Gauge (path l)).mkQ (dot 0 w) at hx
    rw [turn_mk,← map_sub] at hx
    have e := gauge_flux l _ ((eq_mk _ _ _).mp hx.symm)
    rw [map_sub,map_sub,at_zero,conserved,sub_self,sub_zero] at e
    exact e
  · intro hw
    obtain ⟨d,hd,e⟩ := realizes l w hw
    rw [← e,← flatten,kill l d hd]

end Order25.RowIncidence.Geometry.Loop
