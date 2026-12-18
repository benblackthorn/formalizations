module

public import ConductorDescent.Interval.SignedOnlyShort
public import ConductorDescent.Interval.SignedPlaces

/-!
# All three blocks have the same thirty-fifth power

A mixed edge would force an outside cycle unless its projected
difference is trivial. If both rows are mixed, the singletons
alone cannot supply a nonzero projected difference either.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {z : ℂ}

theorem Layout.constant (L : Layout k A) (R : Layout k B) (hk : 0 < k)
    (least : 5 = k.minFac) (tiles : Tiled k A B) (mix : L.p ≠ L.q)
    (i : Fin 3) : L.label i ^ 35 = L.label 2 ^ 35 := by
  by_cases e : i = 2
  · rw [e]
  have first : sizes L.p L.q i = L.p := by
    fin_cases i <;> first | rfl | exact (e rfl).elim
  have diff : sizes L.p L.q i ≠ sizes L.p L.q 2 := by rw [first]; exact mix
  rcases L.allowed i with f | f
  · have last := (L.allowed 2).resolve_left (fun u => diff (f.trans u.symm))
    exact eq_of_div_eq_one ((Panel.mk i 2 f last).fixed R hk least tiles)
  have last := (L.allowed 2).resolve_right (fun u => diff (f.trans u.symm))
  exact (eq_of_div_eq_one ((Panel.mk 2 i last f).fixed R hk least tiles)).symm

theorem Layout.core_fixed (L : Layout k A) (R : Layout k B) (hk : 0 < k)
    (least : 5 = k.minFac) (tiles : Tiled k A B) (mix : L.p ≠ L.q)
    (mem : z ∈ L.core t) : z ^ 35 = 1 := by
  obtain ⟨i,j,x,hx,hy,rfl⟩ := Layout.mem_core.mp mem
  rw [star_eq_inv hk.ne' (L.row _),← div_eq_mul_inv,div_pow,L.projected hx,L.projected hy,
    L.constant R hk least tiles mix i,L.constant R hk least tiles mix j,
    div_self (pow_ne_zero _ (L.nz hk _))]

theorem confine (L : Layout k A) (R : Layout k B) (hk : 0 < k)
    (least : 5 = k.minFac) (tiles : Tiled k A B) (l : L.p ≠ L.q) (r : R.p ≠ R.q)
    (x y : G) : A x ^ 35 = A y ^ 35 := by
  by_contra diff
  have ne : x⁻¹ * y ≠ 1 := fun e => diff (by rw [inv_mul_eq_one.mp e])
  have nz : (A x * star (A y)) ^ 35 ≠ 1 := by
    rw [star_eq_inv hk.ne' (L.row _),← div_eq_mul_inv,div_pow]
    exact div_ne_one_of_ne diff
  have hit : A x * star (A y) ∈ rowBag (correctedList A B (x⁻¹ * y)) := by
    refine Multiset.mem_map.mpr ⟨.inl (some x),mem_univ_val _,?_⟩
    change A x * star (A (x * (x⁻¹ * y))) = _
    rw [mul_inv_cancel_left]
  obtain ⟨q,z,tile,v⟩ := contains_tile (tiles _ ne) hit
  have dv : q ∣ 35 := by
    rcases tile.high least with rfl | rfl | big
    · decide
    · decide
    exact (no_outside L R hk least tiles (.inl l) tile big).elim
  have none : (cycleBag q z).toFinset ∩ free L R (x⁻¹ * y) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨a,b⟩ := mem_inter.mp hw
    apply nz
    rw [cycle_label tile.prime dv v,← cycle_label tile.prime dv (Multiset.mem_toFinset.mp a)]
    rcases mem_insert.mp b with rfl | c
    · exact one_pow _
    exact (mem_union.mp c).elim (L.core_fixed R hk least tiles l)
      (R.core_fixed L hk least tiles.swap r)
  have price := cost_size L R (x⁻¹ * y) (tile.nodup hk)
  rw [none,card_empty,card_cycleBag] at price
  have := tile.cost_le L R
  have := L.shape.one
  have := R.shape.one
  have := tile.high least
  omega

theorem Layout.confine_neg (L : Layout k A) (R : Layout k B) (hk : 0 < k)
    (least : 5 = k.minFac) (tiles : Tiled k A B) (absent : L.s = 0)
    (x y : G) : A x ^ 35 = A y ^ 35 := by
  have mix : L.p ≠ L.q := by have h := L.shape; unfold Shape at h; omega
  have site (w : G) : ∃ i, L.site w = some i :=
    Option.ne_none_iff_exists'.mp fun h => by have := L.marked h; omega
  obtain ⟨i,hi⟩ := site x
  obtain ⟨j,hj⟩ := site y
  rw [L.projected hi,L.projected hj,L.constant R hk least tiles mix i,
    L.constant R hk least tiles mix j]

end ConductorDescent.Interval.SignedEven
