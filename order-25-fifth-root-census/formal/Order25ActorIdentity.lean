module

public import Order25ActorBridge
public import Order25ShiftSlice
import Order25ShiftJordan
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Fintype.Sum

/-! When the rows stay fixed, periodicity of the directions determines the contribution of each
shift. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.CountAct
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Module Offsets
open scoped Classical
open LegendrePairs.Order25.Lines.Orbit (clock Stable stable_iff mass mass_fixed)

section Split
variable {ι : Type} (P : ι → Prop) [DecidablePred P]

/-- Split an index set into those satisfying a predicate and those failing it. -/
def halves : ({i : ι // P i} ⊕ {i : ι // ¬ P i}) ≃ ι where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun i := if h : P i then Sum.inl ⟨i,h⟩ else Sum.inr ⟨i,h⟩
  left_inv := by
    rintro (a|b)
    · change (if h : P a.val then Sum.inl (⟨a.val,h⟩ : {i // P i}) else
          Sum.inr (⟨a.val,h⟩ : {i // ¬ P i})) = Sum.inl a
      rw [dite_eq_left a.property]
    · change (if h : P b.val then Sum.inl (⟨b.val,h⟩ : {i // P i}) else
          Sum.inr (⟨b.val,h⟩ : {i // ¬ P i})) = Sum.inr b
      rw [dite_eq_right b.property]
  right_inv i := by
    by_cases h : P i
    · simp only [dite_eq_left h, Sum.elim_inl]
    · simp only [dite_eq_right h, Sum.elim_inr]

theorem split_sum [Fintype ι] (f : ι → ℕ) :
    (∑ i, f i) = (∑ a : {i : ι // P i}, f a.val) + ∑ b : {i : ι // ¬ P i}, f b.val :=
  (Equiv.sum_comp (halves P) f).symm.trans
    (Fintype.sum_sum_type (fun x => f (halves P x)))
end Split

theorem idle_iff (a : Aff) (L : Labels) :
    Stable (idle,a) L ↔ ∀ k : F, L (clock (idle,a) k) = L k := by
  have norm (l : Line) : normal (idle.trans l.val) = l := normal_line l
  rw [stable_iff]
  change (∀ k : F, normal (idle.trans (L (clock (idle,a) k)).val) = L k) ↔ _
  simp only [norm]

/-- Every assignment of directions is stable when both permutations are identities. -/
def start : Labels ≃ Chosen (idle,translation 0) where
  toFun L := ⟨L,(idle_iff _ _).mpr (fun k => by rw [clock_idle])⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem idle_mass (L : Labels) :
    mass (idle,translation 0) L = 5 ^ finrank F (Q (read L)) := by
  let I : (F → W) →ₗ[F] (F → W) := LinearMap.id
  have ok : ∀ d, d ∈ Gauge L → I d ∈ Gauge L := fun _ h => h
  have every (x : Space L) : x ∈ fixed L (descend L I ok) := by
    obtain ⟨d,rfl⟩ := (Gauge L).mkQ_surjective x
    change descend L I ok ((Gauge L).mkQ d) = (Gauge L).mkQ d
    exact descend_mk L I ok d
  let u : Space L ≃ ↥(fixed L (descend L I ok)) :=
    ⟨fun x => ⟨x,every x⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  refine (mass_fixed (idle,translation 0) L I ok ?_).trans
    ((Nat.card_congr u).symm.trans (weight (Space L)))
  intro d k s
  have z : (d k).val 0 = 0 := (d k).property
  rw [clock_idle]
  change (d k).val s = (d k).val s - (d k).val 0
  rw [z,sub_zero]

theorem zero_score : score (idle,translation 0) = 665625000 := by
  let f := fun L : Labels => (5:ℕ) ^ finrank F (Q (read L))
  have t := via (idle,translation 0) start f (fun L => idle_mass L)
  rw [t,split_sum (fun L : Labels => Common (read L)),
    split_sum (fun L : Nonconstant => Single (read L.val)),← add_assoc]
  exact identity_mass

/-- With rows fixed, stability is periodicity of the direction labels under addition of e. -/
def moved (e : F) : Shift.Stable e ≃ Chosen (idle,translation e) :=
  labels (idle,translation e) (fun L => ∀ k, L (k+e) = L k) (by
    intro L
    rw [idle_iff]
    simp only [clock_add])

theorem moved_score (e : F) (he : e ≠ 0) : score (idle,translation e) = 750 := by
  refine (via _ (moved e) (fun L => 5 ^ finrank F ↥(Shift.Stationary (L.val 0) e)) ?_).trans
    (Shift.mass e he).2
  intro L
  have c : L.val = Shift.Station (L.val 0) := funext (Shift.sole he L)
  change mass (idle,translation e) L.val = _
  rw [c]
  refine at_origin (idle,translation e) (Shift.Station (L.val 0))
    (Shift.pull e) (Shift.preserved (L.val 0) e) rfl ?_
  intro d k s
  rw [clock_add]; rfl

end Order25.RowIncidence.Geometry.CountAct
