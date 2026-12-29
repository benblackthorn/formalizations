module

public import Order25GapPairEdges
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Field.ZMod

public section

/- The free pure coordinates are 25 singleton labels and two
   families of 20 axes, with no duplicated corner. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair

open LegendrePairs.Order25.Lines (tone tone_zero)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- A nonzero frequency or step in the field of five elements. -/
abbrev NZ := {v : F // v ≠ 0}
/-- Representatives for 25 zero-frequency sites and two families of 20 unmixed cycles. -/
abbrev Pure := Axis ⊕ ((F × NZ) ⊕ (F × NZ))
/-- Mode values on the blocks where both frequencies are nonzero. -/
abbrev Mixed := F → F → NZ → NZ → ℂ

theorem nz_size : Fintype.card NZ = 4 := by decide

theorem pure_size : Fintype.card Pure = 65 := by
  simp only [Pure,Fintype.card_sum,Fintype.card_prod,nz_size,F,ZMod.card]

/-- A sample from each unmixed component, at zero in its moving coordinate when it has one. -/
@[expose]
def source : Pure → Axis × Axis
  | .inl a => (a,(0,0))
  | .inr (.inl (k,r)) => ((0,k),(0,r.val))
  | .inr (.inr (s,p)) => ((s,0),(p.val,0))

/-- Read the modes at the 65 chosen unmixed sites. -/
@[expose]
def pureRead (x : Modes) : Pure → ℂ := fun n => x (source n).1 (source n).2

/-- Restrict a mode table to the sites with both frequencies nonzero. -/
@[expose]
def mixedRead (x : Modes) : Mixed := fun s k p r => x (s,k) (p.val,r.val)

/-- Extend the unmixed values along their components and insert the mixed table. -/
@[expose]
def assemble (f : Pure → ℂ) (m : Mixed) : Modes := fun a w =>
  if hp : w.1 = 0 then
    if hr : w.2 = 0 then f (.inl a)
    else f (.inr (.inl (a.2,⟨w.2,hr⟩)))
  else if hr : w.2 = 0 then f (.inr (.inr (a.1,⟨w.1,hp⟩)))
    else m a.1 a.2 ⟨w.1,hp⟩ ⟨w.2,hr⟩

theorem read_pure (f : Pure → ℂ) (m : Mixed) : pureRead (assemble f m) = f := by
  funext n
  rcases n with a|⟨k,r⟩|⟨s,p⟩
  · simp [pureRead,source,assemble]
  · simp [pureRead,source,assemble,r.property]
  · simp [pureRead,source,assemble,p.property]

theorem read_mixed (f : Pure → ℂ) (m : Mixed) : mixedRead (assemble f m) = m := by
  funext s k p r
  simp [mixedRead,assemble,p.property,r.property]

theorem assemble_read {b : Bool} {x : Modes} (h : Edges b 1 x) :
    assemble (pureRead x) (mixedRead x) = x := by
  funext a w
  rcases a with ⟨s,k⟩
  rcases w with ⟨p,r⟩
  by_cases hp : p=0
  · subst p
    by_cases hr : r=0
    · subst r
      simp [assemble,pureRead,source]
    · simpa [assemble,pureRead,source,hr] using (pure_column h s k r hr).symm
  · by_cases hr : r=0
    · subst r
      simpa [assemble,pureRead,source,hp] using (pure_row h s k p hp).symm
    · simp [assemble,mixedRead,hp,hr]

/-- The nonzero frequency obtained by multiplying a difference of distinct labels by u. -/
@[expose]
def hop (u : F) (hu : u ≠ 0) {k l : F} (h : l ≠ k) : NZ :=
  ⟨u*(l-k),mul_ne_zero hu (sub_ne_zero.mpr h)⟩

/-- The weighted edge equations restricted to distinct outer rows and distinct fibres. -/
@[expose]
def MixedEdges (b : Bool) (u : F) (hu : u ≠ 0) (m : Mixed) : Prop :=
  ∀ (s k t l : F) (hs : t ≠ s) (hk : l ≠ k),
    m s k (hop u hu hk) (hop u hu (port_ne k hs)) =
    tone (-(u*tilt b*cost (s,k) (t,l))) *
      m t l (hop u hu hk) (hop u hu (port_ne l hs))

theorem assembly_edges (b : Bool) (u : F) (hu : u ≠ 0)
    (f : Pure → ℂ) (m : Mixed) :
    Edges b u (assemble f m) ↔ MixedEdges b u hu m := by
  have mixed_at (s k t l : F) (hs : t ≠ s) (hk : l ≠ k) :
      assemble f m (s,k) (outFreq u (s,k) (t,l)) =
        m s k (hop u hu hk) (hop u hu (port_ne k hs)) ∧
      assemble f m (t,l) (inFreq u (s,k) (t,l)) =
        m t l (hop u hu hk) (hop u hu (port_ne l hs)) := by
    have eval (i j : F) (p r : NZ) :
        mixedRead (assemble f m) i j p r = m i j p r := by rw [read_mixed]
    exact ⟨eval s k (hop u hu hk) (hop u hu (port_ne k hs)),
      eval t l (hop u hu hk) (hop u hu (port_ne l hs))⟩
  constructor
  · intro h s k t l hs hk
    have e := h (s,k) (t,l)
    obtain ⟨e₁,e₂⟩ := mixed_at s k t l hs hk
    rw [e₁,e₂] at e
    exact e
  · rintro h ⟨s,k⟩ ⟨t,l⟩
    by_cases h₁ : l=k
    · subst l
      by_cases h₂ : t=s
      · subst t
        simp [outFreq,inFreq,cost,tone_zero]
      · have hr : u*(port k t - port k s) ≠ 0 := (hop u hu (port_ne k h₂)).property
        simp only [outFreq,inFreq,cost,sub_self,mul_zero,neg_zero,tone_zero,one_mul,
          assemble,dite_eq_right hr]; rfl
    · by_cases h₂ : t=s
      · subst t
        have hp : u*(l-k) ≠ 0 := (hop u hu h₁).property
        simp only [outFreq,inFreq,cost,sub_self,mul_zero,neg_zero,tone_zero,
          one_mul,assemble,dite_eq_right hp]; rfl
      · obtain ⟨e₁,e₂⟩ := mixed_at s k t l h₂ h₁
        rw [e₁,e₂]
        exact h s k t l h₂ h₁

theorem pure_insert (b : Bool) (f : Pure → ℂ) : assemble f 0 ∈ allClocks b := by
  apply (every_edges b _).mpr
  intro u hu
  apply (assembly_edges b u hu f 0).mpr
  intro s k t l hs hk
  exact (mul_zero _).symm

end LegendrePairs.Order25.FifthCensus.GapPair
end
