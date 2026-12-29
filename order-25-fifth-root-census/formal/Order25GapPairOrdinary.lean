module

public import Order25GapPairPlacement
import Order25LinesEntries

public section

/- Ordinary equivalence allows arbitrary unit gains. Taking corner differences gives fifth-root
rephasings with the same permutations. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone tone_add tone_inj tone_unit)

export LegendrePairs.Order25.FifthCensus.GapData (transposed locus)

/-- The primary evaluations lie in the same ordinary monomial class. -/
abbrev Compare (A B : EMatrix) : Prop := GapData.ordinaryEquiv A B

/-- A specified pair of permutations and additive phases carries exponent table A to B. -/
@[expose]
def Read (A B : EMatrix) (r t : Equiv.Perm Axis) (a b : Axis → F) : Prop :=
  ∀ i j, B i j = A (r i) (t j) + a i + b j

variable {A B C : EMatrix} {r t : Equiv.Perm Axis} {a b : Axis → F}

theorem compare_iff : Compare A B ↔ ∃ r t a b, Read A B r t a b := by
  constructor
  · rintro ⟨r,t,f,g,_,_,e⟩
    let o := origin
    let D : EMatrix := fun i j => A (r i) (t j)
    have entry (i j : Axis) : tone (B i j) = tone (D i j) * f i * g j := e i j
    let a := fun i => B i o - D i o
    let b := fun j => B o j - D o j - a o
    refine ⟨r,t,a,b,?_⟩
    intro i j
    have cross : B i j + B o o + D i o + D o j =
        B i o + B o j + D i j + D o o := by
      apply tone_inj
      simp only [tone_add,entry]
      ring
    change B i j = D i j + a i + b j
    unfold b a
    calc
      _ = B i j+B o o+D i o+D o j - (B o o+D i o+D o j) := by ring
      _ = _ := by rw [cross]; ring
  · rintro ⟨r,t,a,b,e⟩
    refine ⟨r,t,fun i => tone (a i),fun j => tone (b j),
      fun _ => tone_unit _,fun _ => tone_unit _,?_⟩
    intro i j
    change tone (B i j) = tone (A (r i) (t j)) * tone (a i) * tone (b j)
    rw [e i j,tone_add,tone_add]

theorem read_back (e : Read A B r t a b) :
    Read B A r.symm t.symm (fun i => -a (r.symm i)) (fun j => -b (t.symm j)) := by
  intro i j
  rw [e (r.symm i) (t.symm j),r.apply_symm_apply,t.apply_symm_apply]
  ring

theorem read_flip (e : Read A B r t a b) :
    Read (transposed A) (transposed B) t r b a := by
  intro i j
  simp only [transposed,e j i]
  ring

theorem compare_self (A : EMatrix) : Compare A A := by
  refine compare_iff.mpr ⟨Equiv.refl _,Equiv.refl _,fun _ => 0,fun _ => 0,?_⟩
  intro i j
  simp

theorem compare_reverse (h : Compare A B) : Compare B A := by
  obtain ⟨r,t,a,b,e⟩ := compare_iff.mp h
  exact compare_iff.mpr ⟨_,_,_,_,read_back e⟩

theorem compare_flip (h : Compare A B) : Compare (transposed A) (transposed B) := by
  obtain ⟨r,t,a,b,e⟩ := compare_iff.mp h
  exact compare_iff.mpr ⟨_,_,_,_,read_flip e⟩

theorem compare_join (h : Compare A B) (g : Compare B C) : Compare A C := by
  obtain ⟨r,t,a,b,e⟩ := compare_iff.mp h
  obtain ⟨l,k,f,u,d⟩ := compare_iff.mp g
  refine compare_iff.mpr ⟨l.trans r,k.trans t,
    fun i => a (l i) + f i,fun j => b (k j) + u j,?_⟩
  intro i j
  rw [d i j,e (l i) (k j)]
  change A (r (l i)) (t (k j)) + a (l i) + b (k j) + f i + u j =
    A (r (l i)) (t (k j)) + (a (l i) + f i) + (b (k j) + u j)
  ring

theorem twice_flip (A : EMatrix) : transposed (transposed A) = A := rfl

end LegendrePairs.Order25.FifthCensus.GapPair.Projected
end
