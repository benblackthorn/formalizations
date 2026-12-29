module

public import Order25LinesConfig
public import Order25RowCounts

/-! Test the two orders of the indices in the chart on a particular exponent table. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

open Order25.RowIncidence.Geometry (Aff Labels read line_iff normal_line)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Normalize each fibre permutation to fix zero and one. -/
@[expose]
noncomputable def palette (π : Profile) : Labels := fun k =>
  _root_.Order25.RowIncidence.Geometry.normal (π k)

theorem palette_read (L : Labels) : palette (read L) = L := by
  funext k
  exact normal_line (L k)

theorem palette_eq (π σ : Profile) : palette π = palette σ ↔ Align π σ := by
  constructor
  · intro h
    have hc (k : F) : ∃ a : Aff,
        _root_.Order25.RowIncidence.Geometry.act a (π k) = σ k :=
      ((line_iff (σ k) (π k)).mp (congrFun h k).symm).exists
    let a := fun k => Classical.choose (hc k)
    refine ⟨(fun k => (a k).1.val),(fun k => (a k).2),(fun k => (a k).1.property),?_⟩
    intro k s
    exact (congrArg (fun q : Equiv.Perm F => q s) (Classical.choose_spec (hc k))).symm
  · rintro ⟨a,c,ha,h⟩
    funext k
    symm
    apply (line_iff (σ k) (π k)).mpr
    let b : Aff := (⟨a k,ha k⟩,c k)
    have hb : _root_.Order25.RowIncidence.Geometry.act b (π k) = σ k := by
      apply Equiv.ext
      exact fun s => (h k s).symm
    exact ⟨b,hb,fun t ht => _root_.Order25.RowIncidence.Geometry.act_free _ (ht.trans hb.symm)⟩

/-- D is indexed by k,s, while the geometry's displayed physical
    exponent takes its input indexed by s,k. -/
theorem ordered_chart (B : Chart) (s z k y : F) :
    A B (s,z) (k,y) =
      _root_.Order25.RowIncidence.exponent B.π (fun i j => B.D j i) s z k y := rfl

/-- Both index orders vanish on the original rim, but they give 4
    and 3 respectively at the same off-axis slot. -/
def skewTable : Chart := ⟨fun _ => Equiv.refl F,fun k s => k^2*s^3⟩

theorem order_probe :
    A skewTable (1,0) (2,0) = 4 ∧
    _root_.Order25.RowIncidence.exponent skewTable.π skewTable.D 1 0 2 0 = 3 := by
  change ((0 : F)*2 + 2^2*1^3 + 0*1 = 4) ∧
    ((0 : F)*2 + 1^2*2^3 + 0*1 = 3)
  decide

end LegendrePairs.Order25.Lines.Orbit
