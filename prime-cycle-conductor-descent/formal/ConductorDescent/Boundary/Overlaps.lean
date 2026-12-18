module

public import ConductorDescent.Boundary.Moments

/-!
# Support intersections and their projections

The overlap at a right lag counts the pairs of sites in a support. Summing
over a fibre of the quotient map gives the overlap of the projected counts.
A translation or reflection preserves this overlap. For odd `p` and group order
`2p − 1`, two supports related in this way on a nontrivial quotient cannot have
overlaps adding to `p` at every nonidentity lag. Over any nonzero fibre their
combined overlap is even, whereas `p` times the fibre size is odd.

For a support of size `p` in a group of order `2p − 1`, a separate counting
argument gives the strict bounds needed to infer the overlap sum from
divisibility.
-/

public section

namespace ConductorDescent.Boundary

universe u v

namespace Projection

open Finset

variable {G : Type u} [Group G] [Fintype G] {Q : Type v} [AddCommGroup Q] [Fintype Q]

/-- Indicator of membership in a finite set. -/
@[expose]
noncomputable def mark (S : Finset G) (x : G) : ℕ := by
  classical exact if x ∈ S then 1 else 0

/-- The number of pairs in the support at right lag `s`. -/
noncomputable def overlap (S : Finset G) (s : G) : ℕ := ∑ x, mark S x * mark S (x * s)

/-- The number of sites of `S` in the fibre above `b`. -/
@[expose]
noncomputable def profile (π : G →* Multiplicative Q) (S : Finset G) (b : Q) : ℕ := by
  classical exact ∑ x with project π x = b, mark S x

omit [Fintype Q] in
/-- Compute the fibre count of a cycle by summing over exponents. -/
theorem profile_eq [DecidableEq G] [DecidableEq Q]
    (π : G →* Multiplicative Q) {p : ℕ} (u : Fin p → G) (hu : Function.Injective u) (a : Q) :
    profile π (cycleSites p u) a =
      ∑ j, if project π (u j) = a then (1 : ℕ) else 0 := by
  classical
  let f (x : G) := if project π x = a then (1 : ℕ) else 0
  calc
    _ = ∑ x ∈ cycleSites p u, f x := by
      have eq : cycleSites p u = Finset.univ.filter (· ∈ cycleSites p u) := by ext; simp
      conv_rhs => rw [eq, Finset.sum_filter]
      rw [profile, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hq : project π x = a <;> by_cases hx : x ∈ cycleSites p u <;>
        simp [hq, hx, mark, f]
    _ = _ := Finset.sum_image hu.injOn

omit [Fintype Q] in
/-- A permutation of exponents and a relabelling of the quotient transport
the entire profile. -/
theorem profile_equiv [DecidableEq G] (π : G →* Multiplicative Q)
    {p : ℕ} {u v : Fin p → G} (hu : Function.Injective u) (hv : Function.Injective v)
    (σ : Equiv.Perm (Fin p)) (e : Equiv.Perm Q)
    (rel : ∀ j, project π (v (σ j)) = e (project π (u j))) :
    ∀ a, profile π (cycleSites p u) a = profile π (cycleSites p v) (e a) := by
  classical
  intro a
  rw [profile_eq π u hu, profile_eq π v hv]
  let f (j : Fin p) := if project π (v j) = e a then (1 : ℕ) else 0
  simpa only [f, rel, e.apply_eq_iff_eq] using Equiv.sum_comp σ f

/-- Autocorrelation of the fibre counts on the finite abelian quotient. -/
@[expose]
noncomputable def profileCorrelation (f : Q → ℕ) (h : Q) : ℕ := ∑ a, f a * f (a + h)

/-- The shifts mapping to a fixed element of the quotient. -/
@[expose]
noncomputable def fibre (π : G →* Multiplicative Q) (h : Q) : Finset G := by
  classical exact Finset.univ.filter (fun s => project π s = h)

theorem projected_overlap_sum (π : G →* Multiplicative Q) (S : Finset G) (h : Q) :
    (∑ s ∈ fibre π h, overlap S s) = profileCorrelation (profile π S) h := by
  classical
  have fibreSum (x : G) : (∑ s ∈ fibre π h, mark S (x * s)) = profile π S (project π x + h) := by
    have z := Equiv.sum_comp (Equiv.mulLeft x)
      (fun y : G => if project π y = project π x + h then mark S y else 0)
    simpa [fibre, profile, sum_filter] using z
  calc
    _ = ∑ x, mark S x * profile π S (project π x + h) := by
      unfold overlap
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, fibreSum]
    _ = _ := by
      unfold profileCorrelation
      symm
      calc
        _ = ∑ a, ∑ x with project π x = a, mark S x * profile π S (project π x + h) := by
          apply sum_congr rfl
          intro a _
          rw [profile, sum_mul]
          apply sum_congr rfl
          intro x hx
          rw [(mem_filter.mp hx).2]
        _ = _ := sum_fiberwise univ (project π) _

theorem profileCorrelation_translate (f g : Q → ℕ) (c h : Q) (rel : ∀ a, f a = g (a + c)) :
    profileCorrelation f h = profileCorrelation g h := by
  simpa [profileCorrelation, rel, add_right_comm] using
    Equiv.sum_comp (Equiv.addRight c) (fun a => g a * g (a + h))

theorem profileCorrelation_reflect (f g : Q → ℕ) (c h : Q) (rel : ∀ a, f a = g (c - a)) :
    profileCorrelation f h = profileCorrelation g h := by
  let e := Equiv.subLeft (c - h)
  have idx (a : Q) : e a = c - (a + h) := by
    change c - h - a = _
    abel
  have idx' (a : Q) : e a + h = c - a := by
    rw [idx]
    abel
  calc
    _ = ∑ a, g (e a) * g (e a + h) := by
      apply sum_congr rfl
      intro a _
      rw [idx', idx, rel, rel, Nat.mul_comm]
    _ = _ := Equiv.sum_comp e (fun a => g a * g (a + h))

omit [Fintype Q] in
theorem fibre_equal (π : G →* Multiplicative Q) (onto : Function.Surjective π) (h : Q) :
    (fibre π h).card = (fibre π 0).card := by
  classical
  obtain ⟨t, ht⟩ := project_surjective onto h
  have counted (a : Q) : (fibre π a).card = ∑ x : G, if project π x = a then (1 : ℕ) else 0 := by
    simp [fibre, Finset.sum_boole]
  rw [counted, counted]
  have e := Equiv.sum_comp (Equiv.mulRight t) (fun x : G => if project π x = h then (1 : ℕ) else 0)
  simpa [ht, eq_comm] using e.symm

private theorem card_by_fibres (π : G →* Multiplicative Q) (onto : Function.Surjective π) :
    Fintype.card G = Fintype.card Q * (fibre π 0).card := by
  classical
  have c (a : Q) : (∑ x : G with project π x = a, (1 : ℕ)) = (fibre π 0).card := by
    rw [← fibre_equal π onto a]
    simp [fibre]
  have e := Finset.sum_fiberwise Finset.univ (project π) (fun _ => (1 : ℕ))
  simpa only [c, sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_id] using e.symm

/-- Profiles related by translation or reflection contradict the parity on
any nonzero fibre. -/
theorem profile_obstruction {p : ℕ} (po : Odd p) (n : Fintype.card G = 2 * p - 1)
    [Nontrivial Q] (π : G →* Multiplicative Q) (onto : Function.Surjective π)
    (S T : Finset G) (off : ∀ s : G, s ≠ 1 → overlap S s + overlap T s = p)
    (c : Q) (orient : (∀ a, profile π S a = profile π T (a + c)) ∨
      (∀ a, profile π S a = profile π T (c - a))) : False := by
  classical
  obtain ⟨h, hh⟩ := exists_ne (0 : Q)
  have all (s) (hs : s ∈ fibre π h) : overlap S s + overlap T s = p := by
    apply off
    rintro rfl
    exact hh (((mem_filter.mp hs).2).symm.trans (project_one π))
  have same := orient.elim (profileCorrelation_translate _ _ c h)
    (profileCorrelation_reflect _ _ c h)
  have summed := Finset.sum_congr rfl all
  rw [sum_add_distrib, projected_overlap_sum, projected_overlap_sum, same, sum_const,
    nsmul_eq_mul, fibre_equal π onto] at summed
  push_cast at summed
  have d := card_by_fibres π onto
  have posp := po.pos
  have oddG : Odd (Fintype.card G) := ⟨p - 1, by omega⟩
  have oddD := Odd.of_dvd_nat oddG (show (fibre π 0).card ∣ Fintype.card G by
    rw [d]
    exact Nat.dvd_mul_left _ _)
  rcases (oddD.mul po) with ⟨j, hj⟩
  omega

/-! ## Counting crossings and bounding overlaps -/

open scoped Pointwise

variable [DecidableEq G]

/-- Starting sites in `S` whose translate at lag `s` lies in `T`. -/
@[expose]
def selected (S T : Finset G) (s : G) : Finset G := S.filter (fun x => x * s ∈ T)

private theorem selected_mass (S T : Finset G) (s : G) :
    (selected S T s).card = ∑ x, mark S x * mark T (x * s) := by
  classical
  have e (x) : mark S x * mark T (x * s) = if x ∈ S ∧ x * s ∈ T then 1 else 0 := by
    by_cases hs : x ∈ S <;> by_cases ht : x * s ∈ T <;> simp [mark, hs, ht]
  simp only [e, Finset.sum_boole]
  apply congrArg Finset.card
  ext x
  simp [selected]

/-- Compute the overlap by filtering the set of starting sites. -/
theorem overlap_eq (S : Finset G) (s : G) :
    overlap S s = (S.filter (fun x => x * s ∈ S)).card :=
  (selected_mass S S s).symm

private def rightStabilizer (S : Finset G) : Subgroup G where
  carrier := {a | ∀ x : G, x * a ∈ S ↔ x ∈ S}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    rw [← mul_assoc, hb, ha]
  inv_mem' := by
    intro a ha x
    simpa using (ha (x * a⁻¹)).symm

private theorem right_stabilizes_of_full (S : Finset G) (s : G) (full : overlap S s = S.card) :
    s ∈ rightStabilizer S := by
  classical
  have eq : S.filter (fun x => x * s ∈ S) = S :=
    eq_of_subset_of_card_le (filter_subset ..) (by rw [← overlap_eq, full])
  have fw (x : G) (hx : x ∈ S) : x * s ∈ S := by
    have hmem : x ∈ S.filter (fun y => y * s ∈ S) := eq.symm ▸ hx
    exact (Finset.mem_filter.mp hmem).2
  let f (x : S) : S := ⟨x.1 * s, fw _ x.2⟩
  have inj : Function.Injective f :=
    fun _ _ h => Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
  have sur := Finite.surjective_of_injective inj
  intro x
  refine ⟨fun h => ?_, fw x⟩
  obtain ⟨y, hy⟩ := sur (⟨x * s, h⟩ : S)
  obtain yy : y.val = x := mul_right_cancel (congrArg Subtype.val hy)
  exact yy ▸ y.2

omit [Fintype G] [DecidableEq G] in
private theorem right_stabilizer_dvd (S : Finset G) : Nat.card (rightStabilizer S) ∣ S.card := by
  classical
  let H := rightStabilizer S
  have eq : (S : Set G) * (H : Set G) = S := by
    ext x
    constructor
    · rintro ⟨y, hy, a, ha, rfl⟩
      exact (ha y).mpr hy
    · intro hx
      exact ⟨x, hx, 1, H.one_mem, mul_one x⟩
  have h := H.card_mul_eq_card_subgroup_mul_card_quotient (S : Set G)
  rw [eq] at h
  have size : Nat.card (S : Set G) = S.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe _
  rw [size] at h
  rw [h]
  exact dvd_mul_right _ _

/-- Two translates cannot be disjoint by size. A full overlap would yield
a nontrivial stabilizer whose order divides both `p` and `2p - 1`. -/
theorem right_overlap_bounds {p : ℕ} (n : Fintype.card G = 2 * p - 1) (S : Finset G)
    (size : S.card = p) (s : G) (nontriv : s ≠ 1) : 1 ≤ overlap S s ∧ overlap S s < p := by
  classical
  have ppos : 0 < p := by have := Fintype.card_pos (α := G); omega
  constructor
  · by_contra! z
    have ze : overlap S s = 0 := by omega
    rw [overlap_eq, Finset.card_eq_zero] at ze
    let U := S.image (fun x => x * s)
    have dis : Disjoint S U := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      have mem : a ∈ S.filter (fun y => y * s ∈ S) := Finset.mem_filter.mpr ⟨ha, hx⟩
      rw [ze] at mem
      exact notMem_empty _ mem
    have card := Finset.card_le_univ (S ∪ U)
    have inj : Function.Injective (fun a : G => a * s) := fun _ _ h => mul_right_cancel h
    rw [card_union_of_disjoint dis, card_image_of_injective _ inj, size, n] at card
    omega
  · have max : overlap S s ≤ p := by
      rw [overlap_eq, ← size]
      exact card_filter_le _ _
    by_contra! big
    have mem := right_stabilizes_of_full S s (by omega)
    let H := rightStabilizer S
    have A : Nat.card H ∣ p := size ▸ right_stabilizer_dvd S
    have B : Nat.card H ∣ 2 * p - 1 := by
      have dim := H.card_subgroup_dvd_card
      rw [Nat.card_eq_fintype_card (α := G), n] at dim
      exact dim
    have both : Nat.card H ∣ (2 * p - 1) + 1 := by
      rw [show (2 * p - 1) + 1 = 2 * p by omega]
      exact A.trans (dvd_mul_left p 2)
    have one : Nat.card H = 1 := Nat.dvd_one.mp ((Nat.dvd_add_right B).mp both)
    have eq : Subsingleton H := Nat.card_eq_one_iff_unique.mp one |>.1
    exact nontriv (congrArg Subtype.val (eq.elim (⟨s, mem⟩ : H) 1))

/-- Count the sites in `S` according to whether the lag takes them out of `S`. -/
theorem outgoing_mass (S : Finset G) (s : G) : (selected S Sᶜ s).card + overlap S s = S.card := by
  have e := Finset.card_filter_add_card_filter_not (s := S) (fun x => x * s ∈ S)
  simpa only [selected, Finset.mem_compl, overlap_eq, Nat.add_comm] using e

/-- Right translation is bijective, so the same count holds for entries into `S`. -/
theorem incoming_mass (S : Finset G) (s : G) : (selected Sᶜ S s).card + overlap S s = S.card := by
  classical
  rw [selected_mass, overlap, ← Finset.sum_add_distrib]
  have e (x) : mark Sᶜ x * mark S (x * s) + mark S x * mark S (x * s) = mark S (x * s) := by
    by_cases entry : x ∈ S <;> simp [mark, entry]
  simp_rw [e]
  calc
    (∑ x, mark S (x * s)) = ∑ x, mark S x := Equiv.sum_comp (Equiv.mulRight s) (mark S)
    _ = _ := by simp [mark, univ_inter]

/-- The total number of crossings is strictly between zero and `2p`.
Divisibility by `p` fixes the overlap sum. -/
theorem lag_sum_of_divisible {p a b m n : ℕ} (ha : 1 ≤ a ∧ a < p) (hb : 1 ≤ b ∧ b < p)
    (sumA : m + a = p) (sumB : n + b = p) (dv : p ∣ m + n) : a + b = p := by
  obtain ⟨t, ht⟩ := dv
  have tl : t < 2 := by
    by_contra! big
    have d := Nat.mul_le_mul_left p big
    omega
  interval_cases t <;> simp at ht <;> omega

end Projection

end ConductorDescent.Boundary
