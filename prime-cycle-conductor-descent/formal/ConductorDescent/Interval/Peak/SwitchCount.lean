module

public import ConductorDescent.Interval.Peak.Switch
public import ConductorDescent.Interval.Peak.ProtectedJoin

/-!
# Two marked incidences cannot start at marks with a common period of order three
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

open Boundary Rectangle

namespace Balanced

variable {a b : Fin 3 → ℤ} {H K : Finset G} {d : ℤ} {i : Fin 3} {e f : Edge p G}
  {R S : Slots p (Fin 3) G} {t : G}

theorem identify (m : Marked p G H (oddSites (R.lift a)) (R.sites none))
    (g : ClosedGroup H) (ht : t ∈ H) (two : Two a)
    (o : Odd (a i)) (unique : ∀ j, a j = a i → j = i) (x : G) :
    change (gap a (R.slot x) (R.slot (x*t))) ↔
    (x ∈ R.sites (some i) ∧ x*t ∈ oddSites (R.lift a) \ R.sites (some i)) ∨
    (x ∈ oddSites (R.lift a) \ R.sites (some i) ∧ x*t ∈ R.sites (some i)) := by
  have stay : R.slot (x*t) = none ↔ R.slot x = none := by
    simpa only [Slots.mem_sites] using m.keeps (x := x) g ht
  have odd (z : G) : z ∈ oddSites (R.lift a) ↔ Odd (R.lift a z) :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  simp only [mem_sdiff,Slots.mem_sites,odd,Slots.lift,gap]
  cases l : R.slot x with
  | none =>
    rw [stay.mpr l]
    simp [change]
  | some u =>
    cases b : R.slot (x*t) with
    | none => exact False.elim (by have := stay.mp b;rw [l] at this;contradiction)
    | some v =>
      simpa only [Option.elim_some,Option.some.injEq,ne_eq,and_assoc] using split two o unique u v


theorem count_changes (m : Marked p G H (oddSites (R.lift a)) (R.sites none))
    (g : ClosedGroup H) (ht : t ∈ H) (two : Two a)
    (o : Odd (a i)) (unique : ∀ j, a j = a i → j = i) :
    changes R a t =
    cuts (R.sites (some i)) (oddSites (R.lift a) \ R.sites (some i)) t +
      cuts (oddSites (R.lift a) \ R.sites (some i)) (R.sites (some i)) t := by
  let T := R.sites (some i)
  let V := oddSites (R.lift a) \ T
  let U := T.filter fun x => x*t ∈ V
  let W := V.filter fun x => x*t ∈ T
  have v : Disjoint U W :=
    disjoint_left.mpr (fun _ j k => (mem_sdiff.mp (mem_filter.mp k).1).2 (mem_filter.mp j).1)
  change _ = U.card+W.card
  rw [← card_union_of_disjoint v]
  apply congrArg Finset.card
  ext x
  simp only [U,W,mem_union,mem_filter,mem_univ,true_and]
  exact identify m g ht two o unique x

open scoped Pointwise

/-- In either orientation a marked transition uses a uniquely valued slot. -/
@[expose] def End (R : Slots p (Fin 3) G) (a : Fin 3 → ℤ) (d : ℤ) (e : Edge p G) :=
  Two a ∧ ∃ k : Fin 3, (∀ j, a j = a k → j = k) ∧ (Odd (a k) ↔ Odd d) ∧
    ((e.left = R.sites none ∧ e.right = R.sites (some k)) ∨
     (e.left = R.sites (some k) ∧ e.right = R.sites none))

omit [Group G] in
theorem End.reverse (h : End R a d e) : End R a d (turn e) := by
  obtain ⟨o,k,v,t,m⟩ := h
  exact ⟨o,k,v,t,m.elim (fun j => .inr j.symm) (fun j => .inl j.symm)⟩

theorem End.short (h : End R a d e) (pos : 0 < p) (n : Fintype.card G=4*p-1)
    (short : e.left.card+1=p) (eq : e.left*H=e.left) :
    Marked p G H (oddSites (R.lift a)) (R.sites none) ∧
      ∃ k, (∀ j, a j = a k → j = k) ∧ (Odd (a k) ↔ Odd d) ∧ e.right=R.sites (some k) := by
  obtain ⟨v,k,h,o,m⟩ := h
  have sz : (R.sites (some k)).card=p := by simpa using R.card_sites pos (some k)
  have l : e.left=R.sites none ∧ e.right=R.sites (some k) :=
    m.resolve_right (fun w => by rw [w.1,sz] at short;omega)
  rw [l.1] at eq
  refine ⟨⟨n,by rw [odd_card pos (R.lifting a),v],R.card_sites pos none,?_,eq⟩,k,h,o,l.2⟩
  intro x hx
  apply mem_compl.mpr
  intro bad
  have o := (mem_filter.mp bad).2
  rw [Slots.lift,R.mem_sites.mp hx] at o
  exact (by decide : ¬ Odd (0 : ℤ)) o

theorem protect (pp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G=4*p-1)
    (l : End R a d e) (r : End S b d f) (w : Joined e f K)
    (dv : Slots.Divisible R S a b) : Protected e f := by
  intro H g three le lf se sf
  obtain ⟨m,i,hi,oi,eq⟩ := l.short pp.pos n le se
  obtain ⟨v,j,hj,oj,fn⟩ := r.short pp.pos n lf sf
  obtain ⟨u,z⟩ := thin_even g m v (cross_dvd pp (by omega) dv)
  have both : Sparse H e.right ∧ Sparse H f.right := by
    rw [eq,fn]
    by_cases h : Odd d
    · refine thin_odd pp lo g three m v u z (slot_inside R (oi.mpr h)) (slot_inside S (oj.mpr h))
        (by simpa using R.card_sites pp.pos (some i))
        (by simpa using S.card_sites pp.pos (some j)) ?_
      intro t ht
      rw [← count_changes m g ht l.1 (oi.mpr h) hi,← count_changes v g ht r.1 (oj.mpr h) hj]
      exact changes_dvd dv t
    rw [slot_even R (mt oi.mp h) pp.pos m,slot_even S (mt oj.mp h) pp.pos v]
    exact ⟨u,z⟩
  exact sparse_span lo n w g three le lf both.1 both.2

end Balanced

end ConductorDescent.Interval.Peak
