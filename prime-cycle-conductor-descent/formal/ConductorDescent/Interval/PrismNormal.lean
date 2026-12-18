module

public import ConductorDescent.Interval.PrismCentres

/-!
# Choosing a simultaneous representative for both rows

The sum of the two centres is independent of colour.
The first row selects the colour coordinates. Translating
each row separately then gives opposite centres.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Boundary Finset Digits

variable {G : Type u} [Fintype G] [Group G] {a b : G → Fin 49} {ε : Bool}
  {π : G →* Nine.Three}

theorem onto_colour {d : Fin 7} (ne : d ≠ 0) (s : Fin 7) :
    Function.Surjective (fun i => d*i+s) := by
  apply Finite.surjective_of_injective
  intro i j t
  exact (by decide : ∀ d : Fin 7, d ≠ 0 → ∀ i j, d*i = d*j → i = j)
    d ne i j (add_right_cancel t)

theorem normalize (h : Oriented a b equal ε) (n : Fintype.card G = 27)
    (onto : Function.Surjective π) :
    ∃ (x y : G → Fin 49) (e : Bool) (j : Fin 16), Oriented x y equal ε ∧
      centre (table (view π e) x) = canonical j ∧
      centre (table (view (view π e) ε) y) = -canonical j := by
  let A := table π a
  let B := table (view π ε) b
  obtain ⟨j,d,s,e,ne,eq⟩ := covered (centre A)
  obtain ⟨u,hu⟩ := view_onto onto e
    (Multiplicative.ofAdd (signedIndex e (centre A 0) - canonical j s))
  obtain ⟨v,hv⟩ := view_onto (view_onto onto ε) e
    (Multiplicative.ofAdd (signedIndex e (centre B 0) + canonical j s))
  have k := replace h ne s
  refine ⟨_,_,e,j,k.rebase u v,?_,?_⟩
  · funext c
    obtain ⟨i,rfl⟩ := onto_colour ne s c
    rw [moved k.left, changed a _ ne, flipped, hu]
    change signedIndex e (centre A i) - (signedIndex e (centre A 0) - canonical j s) = _
    rw [sub_sub_eq_add_sub, add_sub_right_comm, eq i, sub_add_cancel]
  funext c
  obtain ⟨i,rfl⟩ := onto_colour ne s c
  rw [view_twice, moved k.right, changed b _ ne, flipped, hv]
  change signedIndex e (centre B i) -
    (signedIndex e (centre B 0) + canonical j s) = -canonical j (d*i+s)
  have t : signedIndex e (centre A i) + signedIndex e (centre B i) =
      signedIndex e (centre A 0) + signedIndex e (centre B 0) := by
    have p : centre A i + centre B i = centre A 0 + centre B 0 :=
      aligned (h.diagram n onto) i
    cases e
    · exact p
    simp only [signedIndex,ite_true,← neg_add,p]
  have b := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans t)
  rw [b, show canonical j (d*i+s) = signedIndex e (centre A i) -
    signedIndex e (centre A 0) + canonical j s from
      (sub_add_cancel _ _).symm.trans (congrArg (· + canonical j s) (eq i).symm)]
  abel

end ConductorDescent.Interval.Prism
