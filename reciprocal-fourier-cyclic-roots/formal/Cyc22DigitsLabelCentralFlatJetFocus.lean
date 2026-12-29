module

public import Cyc22DigitsLabelCentralFlatJetRoll

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {y : Labels} {T : Keys} {r s u v x : F}

theorem in_normal (y : Labels) (r : F) : r ∈ normalSet y r :=
  normal_mem.mpr (axle_kills ones (point y r)).2

theorem normal_group (hn : normal y r ≠ 0) (he : T ⊆ normalSet y r) : Coupled y T :=
  coupled_of_word hn (axle_kills _ _).1 (fun _ hx => normal_mem.mp (he hx))

theorem normal_nested (hn : normal y r ≠ 0) (hu : u ∈ normalSet y r) :
    normalSet y r ⊆ normalSet y u := by
  intro x hx
  rw [normal_mem,normal_read]
  exact normal_group hn (Finset.Subset.refl _) _ hu _ hx

theorem normal_focus (hn : normal y r ≠ 0) (hm : normal y u ≠ 0) (hu : u ∈ normalSet y r) :
    normalSet y r = normalSet y u :=
  Finset.Subset.antisymm (normal_nested hn hu)
    (normal_nested hm (normal_nested hn hu (in_normal y r)))

theorem in_chord (y : Labels) (r s : F) :
    r ∈ chord y r s ∧ s ∈ chord y r s := by
  rw [chord_mem,chord_mem]
  constructor
  · unfold incident
    have he : ray y r r = 0 := sub_self _
    rw [he]
    funext i
    fin_cases i <;> simp [axle]
  · unfold incident
    funext i
    fin_cases i <;> simp [axle] <;> ring

theorem chord_nested (hn : ray y r s ≠ 0) (hu : u ∈ chord y r s) (hv : v ∈ chord y r s) :
    chord y r s ⊆ chord y u v := by
  intro x hx
  obtain ⟨a,ha⟩ := read_line hn (chord_mem.mp hu)
  obtain ⟨b,hb⟩ := read_line hn (chord_mem.mp hv)
  obtain ⟨c,hc⟩ := read_line hn (chord_mem.mp hx)
  have hd (i : Fin 3) : ray y u v i = (b-a)*ray y r s i := by
    change point y v i - point y u i = _
    rw [hb,ha]
    ring
  have he (i : Fin 3) : ray y u x i = (c-a)*ray y r s i := by
    change point y x i - point y u i = _
    rw [hc,ha]
    ring
  rw [chord_mem]
  unfold incident
  funext i
  fin_cases i <;> simp [axle,hd,he] <;> ring

theorem chord_focus (hn : ray y r s ≠ 0) (hm : ray y u v ≠ 0)
    (hu : u ∈ chord y r s) (hv : v ∈ chord y r s) :
    chord y r s = chord y u v := by
  have h := chord_nested hn hu hv
  exact Finset.Subset.antisymm h (chord_nested hm (h (in_chord y r s).1) (h (in_chord y r s).2))

theorem on_chord (hy : Clean y) (ht : T.card = 3) (hn : ray y r s ≠ 0)
    (he : T ⊆ chord y r s) : RowLine y T := by
  obtain ⟨u,hu,v,hv,hne⟩ := separated hy ht
  exact ⟨u,hu,v,hv,hne,fun x hx =>
    chord_mem.mp (chord_nested hn (he hu) (he hv) (he hx))⟩

theorem chord_coupled (hy : Clean y) (ht : T.card = 3) (hn : ray y r s ≠ 0)
    (he : T ⊆ chord y r s) : Coupled y T ↔ br (ray y r s) (point y r) ones = 0 := by
  refine ⟨?_,line_meets hn (fun x hx => chord_mem.mp (he hx))⟩
  intro hg
  obtain ⟨u,hu,v,hv,hne⟩ := separated hy ht
  have ha : Coupled y (chord y u v) := by
    apply line_meets hne (fun x hx => chord_mem.mp hx)
    rw [ray_sign,hg u hu v hv,neg_zero]
  rw [← chord_focus hn hne (he hu) (he hv)] at ha
  rw [ray_sign,ha _ (in_chord y r s).1 _ (in_chord y r s).2,neg_zero]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
