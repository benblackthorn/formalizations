module

public import Order25LinesPalette

/-! Identify the phase quotient and the configurations represented by equal classes. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

open Order25.RowIncidence.Geometry (W Q shear range_iff)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Subtract the value at zero to obtain a function vanishing there. -/
@[expose]
def cut (x : F → F) : W := ⟨fun s => x s - x 0,by change x 0 - x 0 = 0; exact sub_self _⟩

/-- Subtract the value at row zero separately from each fibre function. -/
@[expose]
def pack (X : Raw) (k : F) : W := cut (X k)

theorem pack_onto : Function.Surjective pack := by
  intro z
  refine ⟨(fun k s => (z k).val s),?_⟩
  funext k
  apply Subtype.ext
  funext s
  have hz : (z k).val 0 = 0 := (z k).property
  change (z k).val s - (z k).val 0 = (z k).val s
  rw [hz,sub_zero]

/-- Project the normalized fibre functions to the phase quotient by the remaining gauge image. -/
@[expose]
noncomputable def project (π : Profile) (X : Raw) : Q π :=
  (LinearMap.range (shear π)).mkQ (pack X)

theorem project_onto (π : Profile) : Function.Surjective (project π) := by
  intro z
  obtain ⟨d,h⟩ := (LinearMap.range (shear π)).mkQ_surjective z
  obtain ⟨X,rfl⟩ := pack_onto d
  exact ⟨X,h⟩

/-- Orient the quotient subtraction as target minus source. The
    discarded constant d(k) is recovered independently in each slot. -/
theorem project_eq (π : Profile) (X Y : Raw) :
    project π X = project π Y ↔ Residual π X Y := by
  rw [eq_comm]
  unfold project
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,range_iff]
  constructor
  · rintro ⟨f,g,u,h⟩
    refine ⟨f.val,g.val,u,(fun k => Y k 0-X k 0-u k*π k 0),?_⟩
    intro k s
    have he := h k s
    change (Y k s-Y k 0) - (X k s-X k 0) =
      f.val s + k*g.val s + u k*(π k s - π k 0) at he
    calc
      Y k s = ((Y k s-Y k 0) - (X k s-X k 0)) + (X k s-X k 0) + Y k 0 := by ring
      _ = _ := by rw [he]; ring
  · rintro ⟨f,g,b,d,h⟩
    refine ⟨cut f,cut g,b,?_⟩
    intro k s
    change (Y k s-Y k 0) - (X k s-X k 0) =
      (f s-f 0) + k*(g s-g 0) + b k*(π k s - π k 0)
    rw [h k s,h k 0]
    ring

theorem config_eq (B C : Chart) :
    point B = point C ↔ palette B.π = palette C.π ∧
      project B.π B.D = project B.π C.D := by
  rw [point_eq,palette_eq,project_eq]; exact Iff.rfl

end LegendrePairs.Order25.Lines.Orbit
