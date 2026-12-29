module

public import Cyc22FixtureFivePacket

public section

/- Check the five literal shores, not table rank metadata. The
second and third prototypes have the same ordered column labels.
A negative column orientation changes the slope, never the row set. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Prototype row placement using one isolated site and normalized even keys. -/
def RowKeys (X : Nine) (H : Finset F) : Prop :=
  ∀ i, X i=11 ∨ ∃ t : F, X i=place false t ∧ t ∉ H

/-- Prototype column placement using scaled membership in the four-set. -/
def ColKeys (Y : Nine) (s : F) (N : Finset F) : Prop :=
  ∀ i, (∃ t : F, Y i=place false t ∧ Apart (s*t) ∧ s*t ∉ N) ∨
       (∃ t : F, Y i=place true t ∧ s*t ∈ N)

theorem first_row : RowKeys U firstH := by unfold RowKeys; decide
theorem outer_row : RowKeys OuterAP.X outerH := by unfold RowKeys; decide
theorem skew_row : RowKeys Skew.X skewH := by unfold RowKeys; decide
theorem first_col : ColKeys V 1 firstN := by unfold ColKeys Apart; decide
theorem plus_col : ColKeys OuterAP.Y 1 plusN := by unfold ColKeys Apart; decide
theorem minus_col : ColKeys OuterAP.Y (-1) minusN := by unfold ColKeys Apart; decide

theorem nine_into {u : Shore} {X : Nine} (size : u.card=9)
    (hx : Function.Injective X) {a : F} (ha : a≠0) (b : Bool) (r : F)
    (hitAll : ∀ i, place true a * X i + place b r ∈ u) : Motion u X := by
  have unit : place true (a⁻¹) * place true a = 1 := by
    rw [stretch,inv_mul_cancel₀ ha]; decide
  refine (motion_image hx).mpr ⟨place true a,place b r,place true (a⁻¹),unit,?_⟩
  have sub : image9 X (place true a) (place b r) ⊆ u := by
    intro i hi
    obtain ⟨j,rfl⟩ := image9_mem.mp hi
    exact hitAll j
  have empty : u \ image9 X (place true a) (place b r) = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [Finset.card_sdiff_of_subset sub,size,image9_count hx unit]
  ext t
  refine ⟨fun h => sub h,fun h => ?_⟩
  by_contra ne
  have extra := Finset.mem_sdiff.mpr ⟨h,ne⟩
  simp [empty] at extra

/-- Description of the missing residues after translating a parity layer. -/
@[expose]
def Missing (u : Shore) (b : Bool) (r : F) (R : Finset F) : Prop :=
  ∀ t, t ∈ R ↔ t+r ∉ sheet u b

theorem row_motion {u : Shore} {X : Nine} {H R : Finset F} {b : Bool} {r : F}
    (size : u.card=9) (hx : Function.Injective X) (keys : RowKeys X H)
    (short : sheet u (!b)={r}) (miss : Missing u b r R)
    (tr : Triple H R) : Motion u X := by
  obtain ⟨a,ha,eq⟩ := tr
  apply nine_into size hx ha b r
  intro i
  rcases keys i with sing|⟨t,atKey,notHole⟩
  · have z : place true a * 11 = 11 := by
      have h := stretch true a 0
      simpa only [zero_labels.2,mul_zero] using h
    rw [sing,z,(row_labels b r 0).2,← sheet_mem,short]; simp
  · rw [atKey,stretch,(row_labels b r (a*t)).1,← sheet_mem]
    by_contra absent
    have h := (miss (a*t)).mpr absent
    rw [eq] at h
    obtain ⟨s,hs,st⟩ := Finset.mem_image.mp h
    exact notHole ((mul_left_cancel₀ ha st) ▸ hs)

theorem col_motion {u : Shore} {Y : Nine} {s d c : F} {e : Bool}
    (size : u.card=9) (hy : Function.Injective Y) (hd : d≠0) (hs : s≠0)
    (domain : ∀ j, j ∈ pull d c (sheet u e) ∨ j ∈ pull d c (sheet u (!e)) ↔ Apart j)
    (keys : ColKeys Y s (pull d c (sheet u (!e)))) : Motion u Y := by
  have live := mul_ne_zero hd hs
  apply nine_into size hy live e c
  intro i
  have assoc (t : F) : line (d*s) c t = line d c (s*t) := by unfold line; rw [mul_assoc]
  rcases keys i with ⟨t,atKey,away,out⟩|⟨t,atKey,inside⟩
  · have h := ((domain (s*t)).mpr away).resolve_right out
    rw [atKey,(column_labels live e c t).2.1,assoc,← sheet_mem]
    exact (in_pull d c _ _).mp h
  · rw [atKey,(column_labels live e c t).2.2,assoc,← sheet_mem]
    exact (in_pull d c _ _).mp inside

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
