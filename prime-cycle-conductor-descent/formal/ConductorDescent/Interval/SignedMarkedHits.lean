module

public import ConductorDescent.Interval.SignedFrequency

/-!
# Singleton terms at a fixed lag and direction

Each singleton direction supplies at most one actual term. If no
equal-length edge is present, each ordinary direction also supplies
at most one distinct term in a short cycle.
-/

public section

namespace ConductorDescent.Interval.SignedEven.Layout

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r : ℕ} {G : Type u} [Fintype G] [Group G] {A : G → ℂ}
  {t : G} {h z : ℂ}

variable (L : Layout k A)

/-- The products at a given label touching the singleton. -/
@[expose]
noncomputable def special (t : G) (h : ℂ) : Finset ℂ :=
  (univ.filter fun x => (A x * star (A (x*t))) ^ 35 = h ∧
    (L.site x = none ∨ L.site (x*t) = none)).image fun x => A x * star (A (x*t))

theorem special_bound (hk : 0 < k) (ne : h ≠ 1) (t : G) :
    (L.special t h).card ≤ (L.marks h).card := by
  let U := univ.filter fun x => (A x * star (A (x*t))) ^ 35 = h ∧
    (L.site x = none ∨ L.site (x*t) = none)
  have pick (x : G) (hx : x ∈ U) : ∃ e ∈ L.marks h,
      (e.2 = false ∧ L.site x = none) ∨ (e.2 = true ∧ L.site (x*t) = none) := by
    obtain ⟨_,eq,l⟩ := mem_filter.mp hx
    cases a : L.site x with
    | none =>
      cases b : L.site (x*t) with
      | none =>
        rw [L.mark _ a,L.mark _ b,star_one,mul_one,one_pow] at eq
        exact (ne eq.symm).elim
      | some j =>
        rw [L.mark _ a,one_mul,star_eq_inv hk.ne' (L.row _),inv_pow,L.projected b] at eq
        exact ⟨(j,false),mem_filter.mpr ⟨mem_univ _,eq⟩,.inl ⟨rfl,rfl⟩⟩
    | some i =>
      have b := l.resolve_left (by simp [a])
      rw [L.mark _ b,star_one,mul_one,L.projected a] at eq
      exact ⟨(i,true),mem_filter.mpr ⟨mem_univ _,eq⟩,.inr ⟨rfl,b⟩⟩
  choose! e mem side using pick
  have uniq (x y : G) (a : L.site x = none) (b : L.site y = none) : x = y :=
    card_le_one.mp (L.single.le.trans L.shape.one) x (mem_filter.mpr ⟨mem_univ _,a⟩)
      y (mem_filter.mpr ⟨mem_univ _,b⟩)
  apply card_image_le.trans
  apply card_le_card_of_injOn e mem
  intro x hx y hy same
  have sx := side x hx
  have sy := side y hy
  rw [same] at sx
  rcases sx with ⟨f,a⟩ | ⟨f,a⟩ <;> rcases sy with ⟨g,b⟩ | ⟨g,b⟩
  · exact uniq _ _ a b
  · simp [f] at g
  · simp [f] at g
  exact mul_right_cancel (uniq _ _ a b)

theorem without_equal (hk : 0 < k) (rp : r.Prime) (dv : r ∣ 35)
    (ne : z ^ 35 ≠ 1) (miss : z ^ 35 ∉ L.equal) (t : G) :
    ((cycleBag r z).toFinset ∩ L.core t).card ≤ (directions 35 L.label (z ^ 35)).card ∧
      (L.p = L.q → ((cycleBag r z).toFinset ∩ L.core t).card = 0) := by
  let U := (cycleBag r z).toFinset ∩ L.core t
  have lift (y) (hy : y ∈ U) : ∃ i j x,
      L.site x = some i ∧ L.site (x*t) = some j ∧ A x * star (A (x*t)) = y :=
    mem_core.mp (mem_inter.mp hy).2
  choose! i j x src dst act using lift
  have inside (y) (hy : y ∈ U) : A (x y) * star (A (x y*t)) ∈ cycleBag r z := by
    rw [act y hy]
    exact Multiset.mem_toFinset.mp (mem_inter.mp hy).1
  have dir (y) (hy : y ∈ U) : (i y,j y) ∈ directions 35 L.label (z ^ 35) :=
    L.dir hk (dvd_refl 35) (src y hy) (dst y hy) (cycle_label rp dv (inside y hy))
  have diff (y) (hy : y ∈ U) : sizes L.p L.q (i y) ≠ sizes L.p L.q (j y) := by
    intro eq
    exact miss (mem_image.mpr ⟨(i y,j y),mem_filter.mpr ⟨mem_offDiag.mpr
      ⟨mem_univ _,mem_univ _,L.offdiag hk ne (dir y hy)⟩,eq⟩,(mem_filter.mp (dir y hy)).2⟩)
  constructor
  · apply card_le_card_of_injOn (fun y => (i y,j y)) dir
    intro a ha b hb eq
    obtain ⟨left,right⟩ := Prod.mk.inj eq
    have same := L.across hk rp (diff b hb) ((src a ha).trans (congrArg some left)) (src b hb)
      ((dst a ha).trans (congrArg some right)) (dst b hb) (inside a ha) (inside b hb)
    rw [← act a ha,← act b hb,same]
  intro eq
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have one (l : Fin 3) : sizes L.p L.q l = L.q := by fin_cases l <;> simp [sizes,eq]
  exact diff y hy ((one _).trans (one _).symm)

end ConductorDescent.Interval.SignedEven.Layout
