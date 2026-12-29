module

public import Cyc22PlanePivots

/-! Any five tickets, even with coincident values, use one affine base and four offsets. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

theorem affine_five (v : Ticket → Point) (a b c d e : Ticket) :
    FlatFour (offset (v b) (v a)) (offset (v c) (v a))
      (offset (v d) (v a)) (offset (v e) (v a)) ↔ InPlane v {a, b, c, d, e} := by
  rw [bracket_iff]
  constructor
  · rintro ⟨r, s, t, hn, hb, hc, hd, he⟩
    have read (x : Ticket) (h : linearAt r s t (offset (v x) (v a)) = 0) :
        -linearAt r s t (v a) + linearAt r s t (v x) = 0 := by
      rw [offset_form] at h
      linear_combination h
    refine ⟨r, s, t, -linearAt r s t (v a), hn, ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact neg_add_cancel _
    · exact read _ hb
    · exact read _ hc
    · exact read _ hd
    · exact read _ he
  · rintro ⟨r, s, t, u, hn, rel⟩
    have read (x : Ticket) (hx : x ∈ ({a, b, c, d, e} : Finset Ticket)) :
        linearAt r s t (offset (v x) (v a)) = 0 := by
      have ha : u + linearAt r s t (v a) = 0 := rel a (by simp)
      have ht : u + linearAt r s t (v x) = 0 := rel x hx
      rw [offset_form]
      linear_combination ht - ha
    exact ⟨r, s, t, hn, read b (by simp), read c (by simp), read d (by simp), read e (by simp)⟩

/-- Boolean bracket check only on an abstract five-ticket list. -/
@[expose] def fiveTest (v : Ticket → Point) : List Ticket → Bool
  | [a, b, c, d, e] =>
    decide (FlatFour (offset (v b) (v a)) (offset (v c) (v a))
      (offset (v d) (v a)) (offset (v e) (v a)))
  | _ => false

theorem five_test_iff (v : Ticket → Point) (l : List Ticket) (h : l.length = 5) :
    fiveTest v l = true ↔ InPlane v l.toFinset := by
  cases l with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      cases l with
      | nil => simp at h
      | cons c l =>
        cases l with
        | nil => simp at h
        | cons d l =>
          cases l with
          | nil => simp at h
          | cons e l =>
            cases l with
            | nil => simpa [fiveTest] using affine_five v a b c d e
            | cons x l =>
              simp only [List.length_cons] at h
              omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
