module

public import PEShortfallShift

public section
noncomputable section

open PolylogExtractors.Mosaic.Joint renaming fiberAt → fibre

/-! # The expected loss at a fibre of arbitrary size -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {n : ℕ} {L : Type} [Fintype L] {A : Finset L}

/-- Distinct labels obtained by shifting T by y and dropping the Boolean coordinate. -/
@[expose] def labels (d : Word n ≃ L × Bool) (T : Finset (Word n)) (y : Word n) :=
  T.image (fun x => (d (x+y)).1)

/-- Probability a uniform permutation sends all labels after a tilted shift into A. -/
@[expose] def missed (A : Finset L) (d : Word n ≃ L × Bool) (T : Finset (Word n)) :=
  ∑ y, tilt y * coverage A (labels d T y)

/-- Two distinct words of T share a label before shifting. -/
@[expose] def edge (d : Word n ≃ L × Bool) (T : Finset (Word n)) :=
  ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ (d x).1 = (d y).1

theorem matched_pair (d : Word n ≃ L × Bool) {T : Finset (Word n)}
    (e : Fintype.card (Word n) = 2*Fintype.card L)
    (a : 4 ≤ Fintype.card L) (h : 2*A.card = Fintype.card L)
    (w : T.card = 2) (t : edge d T) : 1/4 < missed A d T := by
  obtain ⟨x,hx,y,hy,ne,eq⟩ := t
  have r : x+y ≠ 0 := by rwa [Ne,add_eq_zero_iff_eq_neg,ZModModule.neg_eq_self]
  apply tilt_gain e a r
  · exact fun u => coverage_pair a h (card_image_le.trans_eq w)
  · apply coverage_small a h
    simp only [labels,add_zero]
    exact Nat.le_of_lt_succ ((matched_short d T ⟨x,hx,y,hy,ne,eq⟩).trans_eq w)
  refine coverage_small a h (Nat.le_of_lt_succ (lt_of_le_of_ne (card_image_le.trans_eq w) ?_))
  intro k
  have c := (card_image_iff.mp (k.trans w.symm)) hx hy
  exact ne (c (by dsimp only; rw [← add_assoc,ZModModule.add_self,zero_add,add_comm x y,← add_assoc,
    ZModModule.add_self,zero_add]; exact eq.symm))

theorem missed_line (d : Word n ≃ L × Bool) (T : Finset (Word n))
    (e : Fintype.card (Word n) = 2*Fintype.card L)
    (a : 4 ≤ Fintype.card L) (h : 2*A.card = Fintype.card L)
    (t : 2 ≤ T.card → edge d T) :
    (3-(T.card:ℝ))/4 ≤ missed A d T ∧ (T.card ≠ 1 → (3-(T.card:ℝ))/4 < missed A d T) := by
  have base : 0 ≤ missed A d T := tilt_ge (fun _ => coverage_nn _ _)
  rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨ 4 ≤ T.card by omega)
    with z|z|z|z|z
  · have eq := card_eq_zero.mp z
    subst T
    have l : 1 ≤ missed A d ∅ := tilt_ge (by simp [labels,coverage_empty])
    norm_num
    constructor <;> linarith
  · have l : 1/2 ≤ missed A d T := tilt_ge fun y => coverage_small a h (card_image_le.trans_eq z)
    norm_num [z]
    linarith
  · have l := matched_pair d e a h z (t z.ge)
    norm_num [z]
    exact ⟨l.le,l⟩
  · have l : 0 < missed A d T := by
      refine tilt_strict (fun _ => coverage_nn _ _) ((rates a).1.trans_le (coverage_pair a h ?_))
      simp only [labels,add_zero]
      exact Nat.le_of_lt_succ ((matched_short d T (t (by omega))).trans_eq z)
    norm_num [z]
    exact ⟨l.le,l⟩
  have l : (4:ℝ) ≤ T.card := by exact_mod_cast z
  exact ⟨by linarith,fun _ => by linarith⟩

end PolylogExtractors.Shortfall

end

/-! ## A deterministic half of the edges with too many missing outputs -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {n : ℕ} {L : Type} [Fintype L] {A : Finset L}

theorem many_missing (F : Word n → L) (e : Fintype.card (Word n) = 2*Fintype.card L)
    (a : 4 ≤ Fintype.card L) (h : 2*A.card = Fintype.card L) :
    ∃ (d : Word n ≃ L × Bool) (π : Equiv.Perm L),
      (Fintype.card L:ℝ)/4 <
      ∑ y, tilt y * ∑ w, covered A (labels d (fibre F w) y) π := by
  obtain ⟨d,t⟩ := matching F e
  have g := fun w => missed_line d (fibre F w) e a h (t w)
  have count : ∑ w, (fibre F w).card = 2*Fintype.card L := by
    rw [← e,← card_univ]
    exact (card_eq_sum_card_fiberwise (f := F) (s := univ) (t := univ)
      (fun _ _ => mem_univ _)).symm
  have diff : ∃ w, (fibre F w).card ≠ 1 := by
    by_contra! hg
    simp only [hg,sum_const,card_univ,smul_eq_mul,mul_one] at count
    omega
  obtain ⟨w,hw⟩ := diff
  have strict := sum_lt_sum (s := univ) (fun i _ => (g i).1)
    ⟨w,mem_univ _,(g w).2 hw⟩
  rw [← sum_div,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← Nat.cast_sum,count,
    Nat.cast_mul,Nat.cast_ofNat,show (Fintype.card L:ℝ)*3-2*Fintype.card L =
      Fintype.card L by ring] at strict
  obtain ⟨π,r⟩ := Avg.above (fun π : Equiv.Perm L =>
    ∑ y, tilt y * ∑ w, covered A (labels d (fibre F w) y) π)
  refine ⟨d,π,(strict.trans_le (le_trans ?_ r))⟩
  simp only [missed,coverage,Avg.sum,Avg.cmul,mul_sum]
  exact le_of_eq sum_comm

/-- Words whose permuted labels lie outside A. -/
@[expose] def keepRows (A : Finset L) (d : Word n ≃ L × Bool) (π : Equiv.Perm L) :=
  univ.filter fun x => π (d x).1 ∉ A

theorem rows_card (d : Word n ≃ L × Bool) (π : Equiv.Perm L)
    (h : 2*A.card = Fintype.card L) : (keepRows A d π).card = Fintype.card L := by
  let u := d.trans (Equiv.prodCongr π (.refl Bool))
  have e : (keepRows A d π).map u.toEmbedding = Aᶜ ×ˢ univ := by
    ext w
    rw [mem_map,mem_product,mem_compl]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨(mem_filter.mp hv).2,mem_univ _⟩
    intro hw
    refine ⟨u.symm w,mem_filter.mpr ⟨mem_univ _,?_⟩,u.apply_symm_apply _⟩
    change (u (u.symm w)).1 ∉ A
    rw [u.apply_symm_apply]
    exact hw.1
  rw [← card_map (f := u.toEmbedding),e,card_product,card_univ,Fintype.card_bool,card_compl]
  omega

end PolylogExtractors.Shortfall

end

/-! ## Testing an inaccessible output conditional on the second summand -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {n k u : ℕ}

theorem unobserved {L : Type} [Fintype L] (F : Word n → L)
    (A : Finset L) (d : Word n ≃ L × Bool) (π : Equiv.Perm L)
    (x y : Word n) (hx : x ∈ keepRows A d π) :
    covered A (labels d (fibre F (F (x+y))) y) π = 0 := by
  refine ite_eq_right fun t => (mem_filter.mp hx).2 ?_
  apply t
  refine mem_image.mpr ⟨x+y,in_fibre.mpr rfl,?_⟩
  rw [add_assoc,ZModModule.add_self,add_zero]

theorem gap_score (F : Word n → Word k)
    (A : Finset (Word k)) (d : Word n ≃ Word k × Bool) (π : Equiv.Perm (Word k))
    (h : 2*A.card = Fintype.card (Word k)) (f : Word n → Word u) :
    (∑ y, tilt y * ∑ w, covered A (labels d (fibre F w) y) π) / Fintype.card (Word k) ≤
      adv .sum (flat (keepRows A d π)) tilt (fun x _ => f x) (fun x y => F (x+y)) := by
  let S := keepRows A d π
  let C (y : Word n) (w : Word k) := covered A (labels d (fibre F w) y) π
  let T (v : Word n × Word u) (w : Word k) := 1 - C v.1 w
  have val (v : Word n × Word u) : avg (T v) = 1-avg (C v.1) := by
    rw [show T v = fun w => 1-C v.1 w from rfl,Avg.sub,Avg.const]
  have src : (∑ x, flat S x) = 1 := (from_flat (k := k)
    (show 2^k ≤ S.card by unfold S; rw [rows_card d π h,TV.card])).2.1
  refine le_trans ?_ (TV.bounded (T := T) (fun v w => ?_))
  · unfold TV.score
    have star (x y : Word n) : flat S x * tilt y * 1 *
        (T (y,f x) (F (x+y)) - avg (T (y,f x))) = flat S x * (tilt y * avg (C y)) := by
      by_cases hx : x ∈ S
      · rw [val]
        change flat S x * tilt y * 1 * (1-covered _ _ π - (1-avg (C y))) = _
        rw [unobserved F A d π x y hx]
        ring
      simp [flat,hx]
    change _ ≤ ∑ x, ∑ y, flat S x * tilt y * 1 *
      (T (y,f x) (F (x+y)) - avg (T (y,f x)))
    simp only [star,← mul_sum,← sum_mul,src,one_mul]
    simp only [C,avg,sum_div,mul_div_assoc]
    exact le_rfl
  dsimp only [T,C,covered]
  split <;> norm_num

end PolylogExtractors.Shortfall

end

/-! ## Sharp converse at every integral or half-integral error exponent -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {p : Context} {mode : Mode} {m r : ℕ} {ε : ℝ}

/-- The quarter boundary is strict for sums if the disclosed source can
lose a bit. An extra mass of 1/N at shift zero suffices. -/
theorem quarter_bad (hk : 2 ≤ p.k₁) (e : p.n = p.k₁+1) (l : p.k₂ ≤ p.k₁)
    (F : Word p.n → Word p.k₁) :
    attack p .sum (1/4) (fun x y => F (x+y)) := by
  have s : Fintype.card (Word p.n) = 2 * Fintype.card (Word p.k₁) := by
    rw [TV.card,TV.card,e,pow_succ']
  have a : 4 ≤ Fintype.card (Word p.k₁) := by
    rw [TV.card]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
  obtain ⟨A,_,h⟩ := exists_subset_card_eq (show 2^(p.k₁-1) ≤ (univ : Finset (Word p.k₁)).card by
    rw [card_univ,TV.card]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have t : 2*A.card = Fintype.card (Word p.k₁) := by
    rw [h,TV.card,← pow_succ',Nat.sub_add_cancel (by omega)]
  obtain ⟨d,π,w⟩ := many_missing F s a t
  have v := tilt_source (X := Word p.n) (k := p.k₂)
    (by rw [s,TV.card]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l))
  refine ⟨flat (keepRows A d π),tilt,fun _ => 0,from_flat ?_,v,seen _ _,?_⟩
  · rw [rows_card d π t,TV.card]
  refine lt_of_lt_of_le ?_ (gap_score F A d π t (fun _ => (0:Word p.u)))
  rw [lt_div_iff₀ (by positivity)]
  linarith only [w]

theorem quarter_forbidden (hk : 2 ≤ p.k₁) (e : p.n = p.k₁+1)
    (l : p.k₂ ≤ p.k₁) (len : p.k₁ ≤ m) (F : Word p.n → Word m) :
    attack p .sum (1/4) (fun x y => F (x+y)) := by
  obtain ⟨g,h⟩ := Urn.head_bits len
  obtain ⟨μ,ν,f,x,y,r,b⟩ := quarter_bad hk e l (fun z => g (F z))
  refine ⟨μ,ν,f,x,y,r,b.trans_le ?_⟩
  exact Urn.shrink _ _ _ _ (fun a b => F (a+b)) g h

/-- Here r = 2b − 2. A single report on the first source defeats every
longer map, with the second summand disclosed in the sum problem. -/
theorem longer (a : p.k₁ ≤ p.n) (b : p.k₂ ≤ p.n) (fit : p.u+r+24 ≤ p.small)
    (he : 0 ≤ ε) (hes : (2:ℝ)^(r+2)*ε^2 = 1) (hm : p.optimalBits mode r < m)
    (F : Word p.n × Word p.n → Word m) :
    attack p mode ε (fun x y => F (read mode x y)) := by
  by_cases d : exceptional p mode r
  · obtain ⟨q,u,rfl,rfl,k⟩ := d
    simp only [Context.lack,Disclosure.ambient,Context.available,cond] at q
    have hn : p.n = p.k₁+1 := by omega
    have h := (le_min_iff.mp fit).1
    norm_num at hes
    have eq : ε = 1/4 := by nlinarith only [he,hes]
    rw [eq]
    have ne : p.k₂ ≠ p.n := k.ne
    simp only [Context.optimalBits,Context.bonus,Context.lack,Context.length,
      Context.available,cond,Disclosure.ambient,u,hn,Nat.add_sub_cancel_left,
      Mode.sum,Mode.pair] at hm
    have t : p.k₂ ≠ p.k₁+1 := by omega
    simp [t] at hm
    exact quarter_forbidden (by omega) hn (by omega) (by omega) (fun z => F (z,0))
  exact unrestricted a b fit hes hm d _

end PolylogExtractors.Shortfall

end

/-! ## Optimal explicit length with one-sided converse at all half-bit steps -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

theorem impossible : Impossible :=
  fun _ _ _ _ a b fit he hes hm F => Shortfall.longer a b fit he hes hm F

theorem length_result (f : JointCells.Construction A) :
    Longest A ∧ Impossible ∧ Ordinary A ∧ JointCells.Curve A := by
  have h := JointCells.curve_of f
  exact ⟨longest_of h,impossible,ordinary_of h,h⟩

end PolylogExtractors.Maximum

end

/-! ## Exact lengths and error with the exponent from `Headline.cells` -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

theorem lengths :
    ∃ A, 1 ≤ A ∧ Longest A ∧ Impossible ∧ Ordinary A ∧ JointCells.Curve A := by
  obtain ⟨A,h,_,f⟩ := Headline.cells
  exact ⟨A,h,length_result f⟩

end PolylogExtractors.Maximum

end

/-! ## The least worst error at the specified number of bits -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Highest
variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

theorem floor_price {ε : ℝ} (a : p.k₁ ≤ p.n) (b : p.k₂ ≤ p.n)
    (fit : p.u+p.r ≤ p.small) (q : achieves p m ε) :
    Profile p m - correction p m ≤ ε := by
  obtain ⟨F,hf⟩ := q
  obtain ⟨μ,ν,f,hx,hy,ho,h⟩ :=
    Shortfall.profile (p:=p.toContext) (mode:=m) (r:=p.r) a b fit (fun x y => F (read m x y))
  refine h.trans ?_
  specialize hf μ ν _ hx hy ho
  cases m
  · exact hf
  exact hf.1

theorem mirror_floor {ε : ℝ} (a : p.k₁ ≤ p.n) (b : p.k₂ ≤ p.n)
    (fit : p.u+p.r ≤ p.small) (q : achieves p .pair ε) :
    Profile p .pair - swapped p ≤ ε := by
  obtain ⟨F,hf⟩ := q
  obtain ⟨μ,ν,f,hx,hy,ho,h⟩ :=
    Shortfall.other_order (p:=p.toContext) (r:=p.r) a b fit (fun x y => F (read .pair x y))
  exact h.trans (hf μ ν _ hx hy ho)

end PolylogExtractors.JointCells

end

/-! ## Both orders of the finite minimax comparison with the explicit upper map -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Highest
variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

theorem bracket (f : Maximum.Quality A C m) (h : Screen A C p m) :
    Bracket p m := by
  obtain ⟨F,hF,_⟩ := f
  obtain ⟨fit,hg⟩ := hF ⟨p,h⟩
  let S := {ε : ℝ | achieves p m ε}
  have hc : ∀ b : Bool, (b = true → min (volume p m) (128*2^p.r) ≤ p.H) →
      Profile p m + fee b p.H (load p) ∈ S := fun b t => ⟨F ⟨p,h⟩,hg b t⟩
  have ne : S.Nonempty := ⟨_,hc false (by simp)⟩
  have bd : BddBelow S := ⟨_,fun _ hh => floor_price h.one h.two fit hh⟩
  refine ⟨le_csInf ne (fun _ hh => floor_price h.one h.two fit hh),?_,
    csInf_le bd (hc false (by simp)),fun t => csInf_le bd (hc true (fun _ => t))⟩
  intro hm
  subst m
  exact le_csInf ne (fun _ hh => mirror_floor h.one h.two fit hh)

theorem relax (h : Screen A C p m) (t : B ≤ C) :
    Screen A B p m :=
  ⟨h.len,h.one,h.two,h.four,h.dvd,h.fits.imp
    (fun g => cheaper g (Nat.mul_le_mul_right _ t))
    (fun g => (Nat.mul_le_mul_right _ t).trans g)⟩

end PolylogExtractors.JointCells

end

/-! ## Entropy left over after paying for the joint observation and the loss -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Highest
variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

theorem Screen.reserves (h : Screen A C p m) (hc : 4 ≤ C) :
    p.H+p.u+p.r ≤ p.small := by
  have hh := h.four
  rcases h.fits with ht|ht
  · have h₁ : p.H * (scale p.n+p.u+p.r) ≤ p.small :=
      ((room_powers hh).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < C))).trans
        (Bill.base ht h.upper)
    have h₂ := (Nat.mul_le_mul_left p.H (show 1+p.u+p.r ≤ scale p.n+p.u+p.r by
      unfold scale;omega)).trans h₁
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at h₂
    exact le_trans (Nat.add_le_add (Nat.add_le_add_left
      (Nat.le_mul_of_pos_left _ (by omega : 0 < p.H)) _)
        (Nat.le_mul_of_pos_left _ (by omega : 0 < p.H))) h₂
  have h₀ : 4*size p m ≤ p.small :=
    (Nat.mul_le_mul hc (Nat.le_mul_of_pos_left _ (by positivity : 0 < (p.ρ+1)^2))).trans ht
  have hw : p.H * bits p m ≤ size p m :=
    (Nat.le_mul_of_pos_right _ (layers_pos p m)).trans (Nat.le_add_left _ _)
  have hv : p.H ≤ size p m := (Nat.le_mul_of_pos_right _ (bits_one p m)).trans hw
  have hr : bits p m ≤ size p m :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < p.H)).trans hw
  have hc' := Nat.log_le_self 2 p.H
  have hu : p.u ≤ p.toContext.lack m := Nat.le_add_left _ _
  unfold bits suffix at hr
  omega

theorem normalized_term {a b H : ℕ} (h : H+a+p.r ≤ b) :
    load p * ((2:ℝ)^a/2^b) ≤ 1/(2:ℝ)^H := by
  unfold load
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add,
    ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

end PolylogExtractors.JointCells

end
