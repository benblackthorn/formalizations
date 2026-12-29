module

public import Order25RowFactor
public import Order25LinesActor
import Order25OverlapExponent
import Order25LinesPalette

/-! Analyze the action on pairs of translation directions and the associated gauge terms. -/

public section

namespace Order25.RowIncidence.Physical
open LegendrePairs.Order25.Lines (Chart)
open LegendrePairs.Order25.Lines.Orbit (Gamma point point_eq pull palette palette_eq)
open Geometry (normal line_iff normal_act)

private theorem travel (r p t : Equiv.Perm F)
    (h : normal p = normal t) : normal (r.trans p) = normal (r.trans t) := by
  obtain ⟨a,e,_⟩ := (line_iff _ _).mp h
  have step : r.trans p = Geometry.act a (r.trans t) := by
    rw [← e]
    apply Equiv.ext
    intro s
    rfl
  rw [step,normal_act]

theorem transport (r p t : Equiv.Perm F) :
    normal (r.trans p) = normal (r.trans t) ↔ normal p = normal t := by
  constructor
  · intro h
    have undo (u : Equiv.Perm F) : r.symm.trans (r.trans u) = u := by
      apply Equiv.ext
      intro s
      change u (r (r.symm s)) = u s
      rw [Equiv.apply_symm_apply]
    have u := travel r.symm _ _ h
    rw [undo,undo] at u
    exact u
  · exact travel r p t

theorem pairwise (π : Directions) :
    Common π ↔ ∀ i j, normal (π i) = normal (π j) := by
  rw [constant]
  exact ⟨fun h i j => (h i).trans (h j).symm,fun h k => h k 0⟩

theorem moving (g : Gamma) (B : Chart) : Common (pull g B).π ↔ Common B.π := by
  let f := Geometry.act g.2 (Equiv.refl F)
  rw [pairwise,pairwise]
  change (∀ i j, normal (g.1.trans (B.π (f i))) =
    normal (g.1.trans (B.π (f j)))) ↔ _
  constructor
  · intro h i j
    obtain ⟨u,rfl⟩ := f.surjective i
    obtain ⟨v,rfl⟩ := f.surjective j
    exact (transport g.1 _ _).mp (h u v)
  · exact fun h i j => (transport g.1 _ _).mpr (h (f i) (f j))

theorem gauge {B C : Chart} (e : point B = point C) :
    Common B.π ↔ Common C.π := by
  have h := (palette_eq B.π C.π).mpr ((point_eq B C).mp e).1
  rw [constant,constant]
  change (∀ k, palette B.π k = palette B.π 0) ↔
    (∀ k, palette C.π k = palette C.π 0)
  rw [h]

end Order25.RowIncidence.Physical
