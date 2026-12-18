module

public import ConductorDescent.Interval.SignedSparse

/-!
# Excluding outside primes when a row is mixed

Take a sparsely supplied mixed edge and another label on the
outside axis with no mixed edge. The first edge forces an outside
cycle through every cell of its rectangle. The second label leaves
a cell uncovered.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {v h : ℂ}

theorem contains_tile (cy : Cycles k (rowBag (correctedList A B t)))
    (mem : v ∈ rowBag (correctedList A B t)) :
    ∃ q z, Tile k A B t q z ∧ v ∈ cycleBag q z := by
  have part {X : Multiset ℂ} (c : Cycles k X) (hit : v ∈ X) :
      ∃ q z Y, q.Prime ∧ q ∣ k ∧ z ∈ roots k ∧ Cycles k Y ∧
        X = cycleBag q z + Y ∧ v ∈ cycleBag q z := by
    induction c with
    | nil => simp at hit
    | @cons q z qp qd hz U u ih =>
      rcases Multiset.mem_add.mp hit with first | last
      · exact ⟨q,z,U,qp,qd,hz,u,rfl,first⟩
      obtain ⟨r,w,Y,rp,rd,hw,cy,eq,hv⟩ := ih last
      exact ⟨r,w,_,rp,rd,hw,.cons q z qp qd hz cy,by rw [eq,add_left_comm],hv⟩
  obtain ⟨q,z,Y,qp,qd,hz,c,e,hit⟩ := part cy mem
  exact ⟨q,z,⟨qp,qd,hz,Y,c,e⟩,hit⟩

theorem Panel.outside (P : Panel L) (hk : 0 < k) (least : 5 = k.minFac)
    (tiles : Tiled k A B) (rp : r.Prime) (big : 11 ≤ r)
    (mem : P.step ∈ axis r) (s : Sparse L R P.step) : False := by
  obtain ⟨d,hd,pure⟩ := choose_unmixed L R rp big
  have gd := axis_good rp big hd
  obtain ⟨x,hx,y,hy,avoid,miss⟩ := P.avoid R hk rp big gd
  have ne : x⁻¹ * y ≠ 1 := by
    intro e
    have same := inv_mul_eq_one.mp e
    exact P.ne (Option.some.inj ((L.inside.mp hx).symm.trans
      (same.symm ▸ L.inside.mp hy)))
  have present : A x * star (A y) ∈ rowBag (correctedList A B (x⁻¹ * y)) := by
    refine Multiset.mem_map.mpr ⟨.inl (some x),mem_univ_val _,?_⟩
    change A x * star (A (x * (x⁻¹ * y))) = _
    rw [mul_inv_cancel_left]
  obtain ⟨q,z,tile,hit⟩ := contains_tile (tiles _ ne) present
  have projected := P.projected hk hx hy
  have nz := (axis_good rp big mem).ne
  have large : 11 ≤ q := by
    by_contra! short
    have dv : q ∣ 35 := by
      rcases tile.high least with rfl | rfl | hi
      · decide
      · decide
      omega
    have e := (cycle_label tile.prime dv hit).symm.trans projected
    rw [← e] at s nz
    exact s.contradiction hk least tile dv nz
  have onAxis := tile.step_axis L R hk least large hit (projected.trans_ne nz)
  rw [projected] at onAxis
  obtain rfl := axis_unique rp tile.prime mem ((axis_mem tile.prime).mp onAxis).2
  obtain ⟨w,hw,e⟩ := tile.at_label hk big (tile.base L R hk least big) hd
  have matchP := (cycle_power tile.prime hw).trans (cycle_power tile.prime hit).symm
  rcases beam_cover hk gd.ne pure (Multiset.mem_of_le tile.sub hw) e with cell | cell
  · exact avoid (mem_image.mpr ⟨_,cell,by rw [pow_right_comm,matchP,pow_right_comm]⟩)
  exact miss (mem_image.mpr ⟨_,cell,by rw [pow_right_comm,matchP,pow_right_comm]⟩)

private theorem axis_edge (L : Layout k A) (R : Layout k B) (hk : 0 < k)
    (least : 5 = k.minFac) (tiles : Tiled k A B) (rp : r.Prime) (big : 11 ≤ r)
    (mem : h ∈ axis r) (s : Sparse L R h) (edge : h ∈ L.edges) : False := by
  obtain ⟨P,e⟩ := L.select (L.exact_edge edge (fun u => s.1 (mem_union_left _ u)))
  rcases e with w | w
  · exact P.outside hk least tiles rp big (by rwa [w]) (by rwa [w])
  exact P.outside hk least tiles rp big (by rw [w]; exact axis_inv rp mem)
    (by rw [w]; exact s.reverse)

theorem no_outside (L : Layout k A) (R : Layout k B) (hk : 0 < k)
    (least : 5 = k.minFac) (tiles : Tiled k A B) (mix : L.p ≠ L.q ∨ R.p ≠ R.q)
    {q : ℕ} {z : ℂ} (tile : Tile k A B t q z) (high : 11 ≤ q) : False := by
  obtain ⟨r,rp,big,cover⟩ := full_axis L R hk least tiles mix tile high
  obtain ⟨h,mem,s⟩ := choose_sparse hk mix rp big
  rcases mem_union.mp (cover mem) with left | right
  · exact axis_edge L R hk least tiles rp big mem s left
  exact axis_edge R L hk least tiles.swap rp big mem s.swap right

/-- If one row contains both lengths, every corrected list at a
nonidentity lag splits into five- and seven-cycles. -/
theorem short_of_mixed (L : Layout k A) (R : Layout k B) (hk : 0 < k)
    (least : 5 = k.minFac) (tiles : Tiled k A B) (mix : L.p ≠ L.q ∨ R.p ≠ R.q) :
    ShortLags k A B := by
  intro t ne
  by_contra no
  obtain ⟨q,z,Y,qp,qd,hz,big,cy,eq⟩ := outside_part least (tiles t ne) no
  have tile : Tile k A B t q z := ⟨qp,qd,hz,Y,cy,eq⟩
  exact no_outside L R hk least tiles mix tile big

theorem Panel.fixed (P : Panel L) (R : Layout k B) (hk : 0 < k)
    (least : 5 = k.minFac) (tiles : Tiled k A B) : P.step = 1 := by
  by_contra ne
  obtain ⟨_,_,_,_,tile,big,_⟩ := P.force R hk least tiles ne
  exact no_outside L R hk least tiles (.inl P.mixed) tile big

end ConductorDescent.Interval.SignedEven
