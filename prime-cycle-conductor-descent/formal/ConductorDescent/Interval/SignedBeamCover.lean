module

public import ConductorDescent.Interval.SignedSpokes

/-!
# Products at a label without a mixed edge
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {h z : ℂ} {x y : G}

theorem Layout.beam (L : Layout k A) (hk : 0 < k) (ne : h ≠ 1) (pure : h ∉ L.mixed)
    (eq : (A x * star (A y)) ^ 35 = h) :
    (A x * star (A y)) ^ 5 ∈ L.beams 5 h ∨ (A x * star (A y)) ^ 7 ∈ L.beams 7 h := by
  suffices ∃ r, (r = 5 ∨ r = 7) ∧ (A x * star (A y)) ^ r ∈ L.beams r h by
    obtain ⟨r,f,p⟩ := this
    rcases f with rfl | rfl
    · exact .inl p
    exact .inr p
  cases hx : L.site x with
  | none =>
    cases hy : L.site y with
    | none =>
      rw [L.mark x hx,L.mark y hy,star_one,mul_one,one_pow] at eq
      exact (ne eq.symm).elim
    | some j =>
      refine ⟨_,L.allowed j,mem_union_right _ (mem_image.mpr ⟨(j,false),
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,L.marked hx,rfl⟩,?_⟩)⟩
      · rw [L.mark x hx,one_mul,star_eq_inv hk.ne' (L.row _),inv_pow,L.projected hy] at eq
        exact eq
      rw [L.mark x hx,one_mul,star_eq_inv hk.ne' (L.row _),inv_pow,L.fixed j y hy]
      rfl
  | some i =>
    cases hy : L.site y with
    | none =>
      refine ⟨_,L.allowed i,mem_union_right _ (mem_image.mpr ⟨(i,true),
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,L.marked hy,rfl⟩,?_⟩)⟩
      · rw [L.mark y hy,star_one,mul_one,L.projected hx] at eq
        exact eq
      rw [L.mark y hy,star_one,mul_one,L.fixed i x hx]
      rfl
    | some j =>
      have dir := L.dir hk (dvd_refl 35) hx hy eq
      have same : sizes L.p L.q i = sizes L.p L.q j := by
        by_contra diff
        exact pure (mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_offDiag.mpr
          ⟨mem_univ _,mem_univ _,L.offdiag hk ne dir⟩,diff⟩,(mem_filter.mp dir).2⟩)
      exact ⟨_,L.allowed i,mem_union_left _ (mem_image.mpr ⟨(i,j),
        mem_filter.mpr ⟨dir,rfl,same.symm⟩,(L.common hk hx hy rfl same.symm).symm⟩)⟩

/-- Powers at all equal-length and singleton edges of a given direction. -/
@[expose]
noncomputable def beams (L : Layout k A) (R : Layout k B) (r : ℕ) (h : ℂ) : Finset ℂ :=
  L.beams r h ∪ R.beams r h

theorem beam_cover [Group G] {t : G} (hk : 0 < k) (ne : h ≠ 1) (pure : h ∉ L.mixed ∪ R.mixed)
    (mem : z ∈ rowBag (correctedList A B t)) (eq : z ^ 35 = h) :
    z ^ 5 ∈ beams L R 5 h ∨ z ^ 7 ∈ beams L R 7 h := by
  obtain ⟨(_ | x) | (_ | x),_,rfl⟩ := Multiset.mem_map.mp mem
  · exact (ne (eq.symm.trans (one_pow _))).elim
  · exact (L.beam hk ne (fun e => pure (mem_union_left _ e)) (x := x) (y := x*t) eq).imp
      (mem_union_left _) (mem_union_left _)
  · exact (ne (eq.symm.trans (one_pow _))).elim
  exact (R.beam hk ne (fun e => pure (mem_union_right _ e)) (x := x) (y := x*t) eq).imp
    (mem_union_right _) (mem_union_right _)

theorem Panel.space (P : Panel L) (R : Layout k B) (hk : 0 < k) (good : NontrivialRatio h) :
    (beams L R 5 h).card < (L.block P.j).card ∧
      (beams L R 7 h).card < (L.block P.i).card := by
  have a := L.beam_sizes hk good
  have b := R.beam_sizes hk good
  have s := L.shape
  have := L.shape.one
  have := R.shape.one
  have := P.mixed
  unfold Shape at s
  have d : (beams L R 5 h).card ≤ (L.beams 5 h).card + (R.beams 5 h).card := card_union_le _ _
  have e : (beams L R 7 h).card ≤ (L.beams 7 h).card + (R.beams 7 h).card := card_union_le _ _
  obtain ⟨_,_,_,_,_⟩ := P.wide
  omega

end ConductorDescent.Interval.SignedEven
