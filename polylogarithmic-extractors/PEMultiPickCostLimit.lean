module

public import PEMultiPickRecombine

public section
noncomputable section

/-! # Unconditional approximation of the prescribed list -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

theorem Regime.recombine [Fintype K] {C v H : ℕ} (r : Regime P M n s)
    (cost : PoolCost C) (width : batchScale*scale n ≤ deg j)
    (hp : Source p 0) (hq : Source q 0) (F : X → I → Word n) (L : Y → I → Word n)
    (hv : v ≤ s) (w : I → Word (v*deg j)) (ht : 1 ≤ Fintype.card I)
    (hn : Fintype.card I ≤ n) (hh : Fintype.card I*s ≤ H) (cheap : H < Fintype.card I*n) :
    ∃ A : X → Y → ℂ, Price (recombineCost C (deg j) e f l H) A ∧
      chance p q (fun x y => A x y ≠
       (if ∀ i, packed P M s v ((F x + L y) i) = w i then 1 else 0)) ≤ 1/(2:ℝ)^H := by
  have hi : Fintype.card I ≤ 2^deg j := hn.trans (by
    simpa only [pow_one] using r.hk.reserve_le (by decide : 1 ≤ 20))
  have size : Fintype.card (I → I) ≤ 2^H := by
    rw [Fintype.card_fun]
    refine (Nat.pow_le_pow_left hi _).trans ?_
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left _ r.low).trans hh)
  have small := (Nat.le_mul_of_pos_right (Fintype.card I)
    ((le_trans (by decide) r.hk.width).trans r.low)).trans hh
  unfold recombineCost
  obtain ⟨A,costA,err⟩ := reduce_distinct (H := H) (L := testCost C (deg j) e f l (H+H+1))
    hp hq (packed P M s v) F L w size small (r.solveSubset cost width hp hq F L hv w ht hn hh cheap)
  refine ⟨A,costA,(chance_mono hp hq ?_).trans err⟩
  intro x y bad eq
  apply bad
  rw [eq]
  split_ifs <;> rfl

end PolylogExtractors.Mosaic.Joint

end

/-! ## The folded stride and the interpolation degree -/

section

namespace PolylogExtractors.Mosaic
open Tower

variable {n j a d l e u : ℕ}

@[expose] def gridStride (a : ℕ) : ℕ := ⌊(1-tagSlack/64)*(a:ℝ)⌋₊

theorem IndexRange.stride (h : IndexRange n a) :
    (1-tagSlack/32)*(a:ℝ) ≤ gridStride a ∧ gridStride a + 3*lostBits a ≤ a := by
  have lower := Nat.lt_floor_add_one ((1-tagSlack/64)*(a:ℝ))
  have upper := Nat.floor_le (show 0 ≤ (1-tagSlack/64)*(a:ℝ) from
    mul_nonneg (by norm_num [tagSlack]) (Nat.cast_nonneg _))
  have big : (2*slackDen:ℕ) ≤ (a:ℝ) := by exact_mod_cast h.scale
  have part : (lostBits a:ℝ)*(slackDen:ℝ) ≤ (a:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self a slackDen
  unfold gridStride
  unfold tagSlack at *
  unfold slackDen at big part
  constructor
  · push_cast at big
    linarith only [lower,big]
  have bound : (⌊(1-1/(3:ℝ)^36/64)*(a:ℝ)⌋₊:ℝ) + 3*lostBits a ≤ (a:ℝ) := by
    push_cast at part
    linarith only [upper,part,Nat.cast_nonneg (α := ℝ) (lostBits a)]
  exact_mod_cast bound

theorem IndexRange.room (h : IndexRange n a) (he : l*a = e)
    (len : 318*(a:ℝ) ≤ tagSlack*e) (hd : 1 ≤ d) :
    a + markBits d e < gridStride a * (d*l) := by
  have pos : 0 ≤ 1-tagSlack/16 := by norm_num [tagSlack]
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (1-tagSlack/16)*(d:ℝ)*e by positivity)
  have base := mul_le_mul_of_nonneg_right h.stride.1 (Nat.cast_nonneg (α := ℝ) (d*l))
  have prod : ((d*l:ℕ):ℝ)*a = (d:ℝ)*e := by exact_mod_cast (mul_assoc d l a).trans (by rw [he])
  rw [mul_assoc, mul_comm (a:ℝ), prod] at base
  have width : (1:ℝ) ≤ a := by exact_mod_cast (le_trans (by decide : 1 ≤ 80) h.width)
  have more := mul_le_mul_of_nonneg_left
    (show (e:ℝ) ≤ d*(e:ℝ) by exact_mod_cast Nat.le_mul_of_pos_left e hd)
    (show 0 ≤ tagSlack by norm_num [tagSlack])
  have ht : (a:ℝ) + markBits d e < (gridStride a:ℝ)*↑(d*l) := by
    unfold markBits
    linarith only [base,more,ceil,len,width]
  exact_mod_cast ht

end PolylogExtractors.Mosaic

end

/-! ## Integer budgets for all four folded projections -/

section

namespace PolylogExtractors.Mosaic
open Tower

variable {n a j d e l : ℕ}

theorem IndexRange.degreeBound (h : IndexRange n a) (hl : l ≤ n^3) :
    gridStride a * l * 2^gridStride a * q (level n) ≤ exceptions a := by
  have big := h.large
  have qu : q (level n) ≤ n^2 := by
    have hi := Tower.small n
    unfold deg at hi
    have cap := Nat.mul_le_mul_right n (by omega : 8 ≤ n)
    rw [sq]
    omega
  have cost : gridStride a * l * q (level n) ≤ 2^lostBits a := by
    calc
      _ ≤ n * n^3 * n^2 := Nat.mul_le_mul
        (Nat.mul_le_mul (by have := h.stride.2; have := h.small; omega) hl) qu
      _ = n^6 := by ring
      _ ≤ n^20 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := h.reserve
  rw [mul_right_comm,exceptions]
  apply (Nat.mul_le_mul_right _ cost).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := h.stride.2; omega)

theorem IndexRange.budget (h : IndexRange n (deg j)) (he : l*deg j = e)
    (len : 318*(deg j:ℝ) ≤ tagSlack*e) (hl : l ≤ n)
    (hd : 1 ≤ d) (ds : d ≤ n^2) :
    Folded.Budget n j (d*l) (gridStride (deg j)) (markBits d e) (exceptions (deg j)) := by
  have room := h.room he len hd
  refine ⟨Nat.pos_of_mul_pos_right (by omega : 0 < gridStride (deg j) * (d*l)),
    by have := h.stride.2; omega,room,h.degreeBound ?_⟩
  rw [show (3:ℕ) = 2+1 by decide, pow_succ]
  exact Nat.mul_le_mul ds hl

theorem bundle_price (ha : 1 ≤ a) : bundleCount a ≤ 25800 * 3^36 * a := by
  have b := Nat.mul_le_mul_right (3^36)
    (Nat.mul_le_mul_left 200 (by unfold cutoff; omega : cutoff a ≤ 129*a))
  exact b.trans_eq (by ring)

theorem IndexRange.bundle (h : IndexRange n a) :
    1 ≤ bundleCount a ∧ bundleCount a ≤ n^2 := by
  have ha := h.width
  have low : 25800 * 3^36 ≤ n := by
    have hh : 3*slackDen ≤ a := by
      by_contra! bad
      have l : lostBits a < 3 :=
        (Nat.div_lt_iff_lt_mul den_pos).mpr bad
      have small := h.reserve.trans (Nat.pow_le_pow_right (by decide) (by omega : lostBits a ≤ 2))
      have := h.large
      exact absurd small (by have := Nat.le_self_pow (show 20 ≠ 0 by decide) n; omega)
    exact (by unfold slackDen at hh; omega : 25800 * 3^36 ≤ a).trans h.small
  rw [sq]
  exact ⟨by unfold bundleCount cutoff; omega,
    (bundle_price (by omega)).trans (Nat.mul_le_mul low h.small)⟩

end PolylogExtractors.Mosaic

end

/-! ## Quadratic costs in the row width -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {a b e f l h x y u v s t : ℕ}

theorem combine_sum (hx : x ≤ s*u) (hy : y ≤ t*u) : x+y ≤ (s+t)*u := by
  rw [add_mul]
  exact Nat.add_le_add hx hy

theorem combine_product (hx : x ≤ s*u) (hy : y ≤ t*v) : x*y ≤ (s*t)*(u*v) :=
  (Nat.mul_le_mul hx hy).trans_eq (by ring)

theorem fixed_cost (n : ℕ) (hu : 1 ≤ u) : n ≤ n*u := Nat.le_mul_of_pos_right _ hu

theorem unit_cost (n : ℕ) : n ≤ 1*n := by rw [one_mul]

theorem scale_cost (k : ℕ) (hx : x ≤ s*u) : k*x ≤ k*s*u := by
  rw [mul_assoc]
  exact Nat.mul_le_mul_left k hx

theorem square_cost (ha : 1 ≤ a) (hx : x ≤ s*a) : x ≤ s*(a*a) :=
  hx.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ha))

structure RateCard (b a e f l : ℕ) : Prop where
  pos : 1 ≤ a
  bundle : bundleCount a ≤ b*a
  data : siteBits e f l ≤ b*a

@[expose] def ledgerRate (b : ℕ) := b*b + (1+b+1)*20 + (1+(b+1)+2)
@[expose] def cutRate (b : ℕ) := b*b + 129*(1+1+b)
@[expose] def thresholdRate (b : ℕ) := 2*ratio*(ledgerRate b+4+2)

theorem RateCard.panel (r : RateCard b a e f l) : panelBits a e f l ≤ b*b*(a*a) :=
  combine_product r.bundle r.data

theorem RateCard.cut (r : RateCard b a e f l) : cutPrice a e f l ≤ cutRate b*(a*a) :=
  combine_sum r.panel (combine_product (by unfold cutoff; have := r.pos; omega :
    cutoff a ≤ 129*a) (combine_sum (combine_sum (unit_cost a) (fixed_cost 1 r.pos)) r.data))

theorem RateCard.ledger (r : RateCard b a e f l) :
    ledgerBits a e f l ≤ ledgerRate b*(a*a) := by
  have one := fixed_cost 1 r.pos
  have left := combine_sum (combine_sum (unit_cost a) r.data) one
  exact combine_sum (combine_sum r.panel (combine_product left le_rfl))
    (square_cost r.pos (combine_sum (combine_sum (unit_cost a) (combine_sum r.data one))
      (fixed_cost 2 r.pos)))

theorem RateCard.limit (r : RateCard b a e f l) :
    threshold a e f l ≤ thresholdRate b*(a*a) :=
  scale_cost (2*ratio) (combine_sum (combine_sum r.ledger
    (square_cost r.pos (show 4*a ≤ 4*a from le_rfl))) (fixed_cost 2 (Nat.mul_pos r.pos r.pos)))

end PolylogExtractors.Mosaic.Joint

end

/-! ## The panel load and the number of record exchanges -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {a h x y u v s t : ℕ}

theorem combine_rev (hx : x ≤ s*u) (hy : y ≤ t*v) : x*y ≤ (s*t)*(v*u) :=
  (combine_product hx hy).trans_eq (by rw [mul_comm u v])

theorem raise_price (ha : 1 ≤ a) (hx : x ≤ s*h) : x ≤ s*(h*(a*a)) :=
  hx.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.mul_pos ha ha)))

@[expose] def degreeRate := ratio*1048576
@[expose] def lengthRate := 1+degreeRate
@[expose] def miniRate := ratio*(1024*4)
@[expose] def roundsRate := ratio*lengthRate + miniRate

theorem length_cost (h : ℕ) : h + degreeLimit h ≤ lengthRate*h :=
  combine_sum (unit_cost h) (le_of_eq (show degreeLimit h = degreeRate*h by
    unfold degreeLimit degreeRate batch bigKeep; rw [mul_assoc]))

theorem mini_cost (ha : 1 ≤ a) (hh : a ≤ h) :
    a*batch (smallKeep a h) ≤ miniRate*h := by
  have b := (pivot_counts ha hh).2
  have z := (Nat.mul_le_mul_right (pivotCount a h) (Nat.le_succ a)).trans b
  unfold batch smallKeep miniRate
  rw [mul_left_comm a ratio,mul_left_comm a 1024]
  exact scale_cost _ (scale_cost _ z)

theorem mini_short (ha : 1 ≤ a) (hh : a ≤ h) :
    batch (smallKeep a h) ≤ miniRate*h :=
  (Nat.le_mul_of_pos_left _ ha).trans (mini_cost ha hh)

theorem rounds_cost (ha : 1 ≤ a) (hh : a ≤ h) :
    let m := smallKeep a h
    let N := h + degreeLimit h
    (N/m+1)*batch m ≤ roundsRate*h := by
  intro m N
  rw [add_mul,one_mul]
  refine combine_sum ?_ (mini_short ha hh)
  unfold batch
  rw [mul_left_comm (N/m)]
  exact scale_cost ratio ((Nat.div_mul_le_self N m).trans (length_cost h))

end PolylogExtractors.Mosaic.Joint

end

/-! ## A single rate for every patch and the final groups -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {a b e f l h C D : ℕ}

@[expose] def bundleRate (C b : ℕ) :=
  b*b*miniRate + b*b*miniRate + C*(2+3*miniRate)*3*(3+b)
@[expose] def indexRate (b : ℕ) := b*b*4 + lengthRate*(b*b+1+1)
@[expose] def patchRate (b D : ℕ) := lengthRate + ((1+ledgerRate b+1)*roundsRate+D)

theorem RateCard.groups (r : RateCard b a e f l) (hh : a ≤ h) :
    groupCost C a e f l h ≤ bundleRate C b*(h*(a*a)) := by
  have z := combine_rev r.panel (mini_short r.pos hh)
  have k : 3*a*batch (smallKeep a h) ≤ 3*miniRate*h := by
    rw [mul_assoc 3 a]
    exact scale_cost 3 (mini_cost r.pos hh)
  have p := combine_sum (show 2*h ≤ 2*h from le_rfl) k
  have d := combine_sum (show 3*a ≤ 3*a from le_rfl) r.data
  refine combine_sum (combine_sum z z) ?_
  rw [← mul_assoc h a]
  exact combine_product (combine_product (scale_cost C p) le_rfl) d

theorem RateCard.names (r : RateCard b a e f l) (hh : a ≤ h) :
    indices a e f l (pivotCount a h) (h+degreeLimit h) ≤ indexRate b*(h*(a*a)) := by
  have piv : pivotCount a h ≤ 4*h :=
    (Nat.le_mul_of_pos_left _ (show 0 < a+1 by omega)).trans (pivot_counts r.pos hh).2
  have one := fixed_cost 1 (Nat.mul_pos r.pos r.pos)
  exact combine_sum (combine_rev r.panel piv)
    (combine_product (length_cost h) (combine_sum (combine_sum r.panel one) one))

theorem RateCard.patches (r : RateCard b a e f l) (hh : a ≤ h) {z : ℕ}
    (hz : z ≤ D*(h*(a*a))) :
    let m := smallKeep a h
    let N := h + degreeLimit h
    patchCost a e f l m (N / m + 1) N z ≤ patchRate b D*(h*(a*a)) := by
  intro m N
  refine combine_sum (raise_price r.pos (length_cost h)) (combine_sum ?_ hz)
  have quote : quoteBits a e f l (batch m)+1 ≤
      ((1+ledgerRate b+1)*(a*a))*batch m := by
    rw [add_mul (1+ledgerRate b),add_mul]
    have one := fixed_cost 1 (Nat.mul_pos r.pos r.pos)
    have pos : 0 < m := by unfold m smallKeep pivotCount; positivity
    exact Nat.add_le_add (Nat.mul_le_mul_right _
      (combine_sum (square_cost r.pos (unit_cost _)) r.ledger))
      (one.trans (Nat.le_mul_of_pos_right _ (batch_pos pos)))
  refine le_trans (Nat.mul_le_mul_left _ quote) ?_
  rw [mul_left_comm (N/m+1)]
  exact combine_rev le_rfl (rounds_cost r.pos hh)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Uniform rank coefficients for the event of prescribed answers -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {a b e f l h C H : ℕ}

@[expose] def restRate (C b : ℕ) := 2*indexRate b + 2*patchRate b (bundleRate C b)
@[expose] def rowRate (C b : ℕ) :=
  lengthRate + (lengthRate*(cutRate b+2) +
    (lengthRate+(bundleRate C b + lengthRate*cutRate b)) + restRate C b)

theorem RateCard.row (r : RateCard b a e f l) (hh : a ≤ h) :
    shortCost C a e f l h (h+degreeLimit h) ≤ rowRate C b*(h*(a*a)) := by
  have names := r.names hh
  have pools := r.groups (C := C) hh
  have patches := r.patches hh pools
  have len := length_cost h
  have l := raise_price r.pos len
  have cut := combine_sum r.cut (fixed_cost 2 (Nat.mul_pos r.pos r.pos))
  exact combine_sum l (combine_sum (combine_sum (combine_product len cut)
    (combine_sum l (combine_sum pools (combine_product len r.cut))))
      (combine_sum (scale_cost 2 names) (scale_cost 2 patches)))

@[expose] def totalRate (C b : ℕ) :=
  2*1 + (3*degreeRate +
    (2*1 + (1 + 2*(thresholdRate b*degreeRate + 8*1)) + rowRate C b))

theorem RateCard.total (r : RateCard b a e f l) (hh : a ≤ h) :
    testCost C a e f l h ≤ totalRate C b*(h*(a*a)) := by
  have ha := r.pos
  have y := square_cost ha (show a+1 ≤ 2*a by omega)
  have z := square_cost ha (show 2*a+1 ≤ 3*a by omega)
  have w := square_cost ha (show 3*(a+1)+2 ≤ 8*a by omega)
  have len : degreeLimit h ≤ degreeRate*h := by
    unfold degreeLimit degreeRate batch bigKeep
    rw [mul_assoc]
  have u := combine_rev y (unit_cost h)
  exact combine_sum u (combine_sum (combine_rev z len) (combine_sum
    (combine_sum u (combine_sum (raise_price ha (unit_cost h)) (scale_cost 2
      (combine_sum (combine_rev r.limit len) (combine_rev w (unit_cost h)))))) (r.row hh)))

@[expose] def finalRate (C b : ℕ) := 1+(1+3+totalRate C b*3)

theorem RateCard.final (r : RateCard b a e f l) (hh : a ≤ H) :
    recombineCost C a e f l H ≤ finalRate C b*(H*(a*a)) := by
  have ha := r.pos
  have x := raise_price ha (unit_cost H)
  have y : H+H+1 ≤ 3*H := by omega
  refine combine_sum x (combine_sum (combine_sum x (raise_price ha y)) ?_)
  refine (r.total (C := C) (show a ≤ H+H+1 by omega)).trans ?_
  rw [mul_assoc (totalRate C b) 3,← mul_assoc 3 H]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ y)

end PolylogExtractors.Mosaic.Joint

end
