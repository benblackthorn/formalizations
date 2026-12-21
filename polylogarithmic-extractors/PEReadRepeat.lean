module

public import PEReadTrim

public section
noncomputable section

/-! # Direct polynomial evaluation for short output lengths -/

section

namespace PolylogExtractors.Stagger
open Readout Tower

@[expose] def direct : Kernel := fun _ v j r w =>
  let i := level (j+4*v)
  leaf i j (window (deg i + deg i) 0 r) w

theorem direct_runs : Runs direct := by
  intro X m n v j f r w hn hv hj hr hw
  let i := fun x => level (j x+4*v x)
  have a : Small m f (fun x => q (i x)) := (hj.add ((Small.const 4).mul hv)).qLevel
  exact Program.leaf (j := i) (y := w)
    (r := fun x => window (deg (i x) + deg (i x)) 0 (r x))
    a hj hn (hr.extract (a.degree.add a.degree) (.const 0)) hw

theorem direct_linear : Linear direct := by
  intro n v j r x y
  exact leaf_add (level (j+4*v)) j _ x y

theorem size_of_scale {n v : ℕ} (h : scale n ≤ v) : n ≤ 2^v := by
  have hl := Nat.le_pow_clog (by decide : 1 < 2) (2*n)
  unfold scale at h
  exact le_trans (by omega : n ≤ 2^Nat.clog 2 (2*n))
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem direct_accurate : Accurate direct (fun v j => j ≤ 2^144*v) := by
  intro n v j k hv hk _ hj
  have h : Sound (leaf (m := n) (level (j+4*v)) j) k (1/(2:ℝ)^v) :=
    leaf_sound_of_lengths (by omega) (le_trans (by omega) (large (j+4*v))) (size_of_scale hv)
  apply pad_sound h
  have := small (j+4*v)
  unfold scale at hv
  unfold seed
  omega

/-- The two choices have the same seed and output lengths. -/
@[expose] def combine (A : Kernel) : Kernel := fun n v j =>
  if j ≤ 2^144*v then direct n v j else A n v j

theorem combine_works {A : Kernel} (run : Runs A) (lin : Linear A)
    (acc : Accurate A (fun v j => 2^144*v < j)) : Works (combine A) := by
  constructor
  · intro X m n v j f r w hn hv hj hr hw
    have h0 := direct_runs (r := r) (w := w) hn hv hj hr hw
    have h1 := run (r := r) (w := w) hn hv hj hr hw
    refine (hj.p.chooseLE ((Program.const (2^144)).mul hv.p) h0 h1).agree fun x => ?_
    unfold combine
    split <;> rfl
  · intro n v j r x y
    unfold combine
    split
    · exact direct_linear _ _ _ _ _ _
    · exact lin _ _ _ _ _ _
  · intro n v j k hv hk hn _
    unfold combine
    split
    · exact direct_accurate hv hk hn (by assumption)
    · exact acc hv hk hn (by omega)

end PolylogExtractors.Stagger

end

/-! ## Linear reads sized by the ratio of output to accuracy -/

section

namespace PolylogExtractors.Readout
open Tower

/-- Data common to every layer. -/
structure Depth where
  n : ℕ
  v : ℕ
  d : ℕ
  hv : scale n ≤ v

namespace Depth

@[expose] def D (a : Depth) := 1 + a.d
end Depth
end PolylogExtractors.Readout

end

/-! ## Polynomial bounds and register programs for the lengths of a binary read -/

section

namespace PolylogExtractors.Readout

open Tower

variable {X : Type}

/-- The inputs that determine the lengths shared by all levels. -/
structure DepthProgram (n : X → ℕ) (v : X → ℕ → ℕ) (a : X → Depth) : Prop where
  /-- Input length. -/
  dim : Small n v (fun x => (a x).n)
  /-- Precision exponent. -/
  err : Small n v (fun x => (a x).v)
  /-- Logarithm of the output to precision ratio. -/
  ratio : Small n v (fun x => (a x).d)

namespace DepthProgram

variable {n k i : X → ℕ} {v : X → ℕ → ℕ} {a : X → Depth}

theorem D (s : DepthProgram n v a) : Small n v (fun x => (a x).D) :=
  (Small.const 1).add s.ratio

end DepthProgram
end PolylogExtractors.Readout

end

/-! ## Linear folded projections and their uniform evaluation -/

section

namespace PolylogExtractors

open Tower

theorem Vertex.folded_add {n : ℕ} (j i l u : ℕ) (z : K j) (x y : Word n) :
    folded j i l u z (x+y) = folded j i l u z x + folded j i l u z y := by
  funext w
  simp only [folded, Strip.pack, row_add, Polynomial.eval_add, map_add, Pi.add_apply]

namespace Program

variable {X : Type} {n m i j r h : X → ℕ} {v : X → ℕ → ℕ}
  {z : (x : X) → K (j x)} {y : (x : X) → Word (m x)}

/-- At block t, evaluate the row with index h * t at the supplied field element. -/
theorem folded
    (s : Small n v (fun x => q (j x))) (u : Small n v (fun x => q (i x)))
    (c : Small n v r) (stride : Small n v h) (d : Small n v m)
    (a : Program n v (fun x => encoded (z x))) (b : Program n v (fun x => number (y x))) :
    Program n v (fun x => number (Vertex.folded (j x) (i x) (r x) (h x) (z x) (y x))) := by
  unfold Vertex.folded
  apply pack c s.degree
  exact rowKValue (j := fun w : Steps r => j w.1) (i := fun w : Steps r => i w.1)
    (z := fun w : Steps r => z w.1) (y := fun w : Steps r => y w.1)
    (s.ix r) (u.ix r) ((stride.ix r).mul c.index) (d.ix r) (a.ix r) (b.ix r)

end Program
end PolylogExtractors

end

/-! ## From list recovery to average marked mass -/

section

open Classical Finset

namespace PolylogExtractors.Readout

variable {n m e b k r h : ℕ} {P : Word e → Word n → Word m}

/-- Outside the exceptional set, at most `h` seeds mark each input.
The source cap bounds the mass of the exceptional inputs. -/
theorem marked_of_lists
    (hb : ∀ D : Word e → Finset (Word m), (∀ i, (D i).card ≤ 2^b) →
      (univ.filter fun x => h < (univ.filter fun t => P t x ∈ D t).card).card ≤ 2^r) :
    Marked P k b ((h:ℝ)/2^e + 2^r/2^k) := by
  intro μ hμ
  let D (t : Word e) := Net.heavy μ b (P t)
  let hits (x : Word n) := (univ.filter fun t => P t x ∈ D t).card
  have few : (univ.filter fun x => h < hits x).card ≤ 2^r :=
    hb D fun t => Net.short hμ b (P t)
  calc
    _ = ∑ x, μ x * ((hits x : ℝ)/2^e) := by
      simp only [fair, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_sum, ← mul_sum, sum_boole, mul_left_comm, one_div, inv_mul_eq_div]
      unfold hits
      congr 4
      ext t
      simp only [D, Net.heavy, mem_filter, mem_univ, true_and]
      apply iff_of_eq
      congr 1
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> rfl
    _ ≤ ∑ x, (μ x * ((h:ℝ)/2^e) + if h < hits x then 1/(2:ℝ)^k else 0) := by
      refine sum_le_sum fun x _ => ?_
      split
      · have cap : hits x ≤ 2^e := (card_le_univ _).trans_eq (TV.card e)
        have frac : (hits x : ℝ)/2^e ≤ 1 :=
          (div_le_one (by positivity)).mpr (by exact_mod_cast cap)
        exact (mul_le_of_le_one_right (hμ.1 x) frac).trans
          ((hμ.2.2 x).trans (le_add_of_nonneg_left (mul_nonneg (hμ.1 x) (by positivity))))
      · rename_i hx
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by exact_mod_cast le_of_not_gt hx) (by positivity)) (hμ.1 x)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, hμ.2.1, one_mul, ← sum_filter, sum_const,
        nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast few) (by positivity))

/-- Each term in the marked mass bound is at most `1 / 2^c`. -/
theorem marked_of_lists_pow {c : ℕ}
    (hb : ∀ D : Word e → Finset (Word m), (∀ i, (D i).card ≤ 2^b) →
      (univ.filter fun x => h < (univ.filter fun t => P t x ∈ D t).card).card ≤ 2^r)
    (hh : 2^c * h ≤ 2^e) (hk : r + c ≤ k) :
    Marked P k b (2/(2:ℝ)^c) := by
  intro μ hμ
  have seeds : (h:ℝ)/2^e ≤ 1/(2:ℝ)^c := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast hh
  have inputs : (2:ℝ)^r/2^k ≤ 1/(2:ℝ)^c := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hk
  exact (marked_of_lists hb μ hμ).trans ((add_le_add seeds inputs).trans_eq (by
    rw [← add_div]
    norm_num))

end PolylogExtractors.Readout

end

/-! ## List recovery from folded field evaluations -/

section

open Classical

namespace PolylogExtractors.Vertex

open Finset Tower Polynomial

variable {n i j h k l u : ℕ}

/-- Expand each sampled row into its u successive Frobenius powers. -/
private def foldTest (i : ℕ) (c : Word (u*l) → K j) (x : Word n) :=
  ∑ a, C (c a) * ∏ t : Fin (u*l),
    (row j i (u*(t.val/u)) x ^ 2^(t.val%u)) ^ (a t).val

private theorem fold_degree (i : ℕ) (c : Word (u*l) → K j) (x : Word n) (hu : 0 < u) :
    (foldTest i c x).natDegree ≤ u*l*2^u*q i := by
  apply natDegree_sum_le_of_forall_le
  intro a _
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  refine (sum_le_sum (g := fun _ => 2^u*q i) ?_).trans (by simp [mul_assoc])
  intro t _
  rw [natDegree_pow,natDegree_pow]
  have bit : (a t).val ≤ 1 := Nat.le_of_lt_succ (ZMod.val_lt _)
  have e : 2^(t.val%u) ≤ 2^u := Nat.pow_le_pow_right (by decide) (Nat.mod_lt _ hu).le
  have d := (row_degree x j i (u*(t.val/u))).trans (Nat.sub_le _ _)
  simpa only [one_mul] using Nat.mul_le_mul bit (Nat.mul_le_mul e d)

private theorem fold_root {c : Word (u*l) → K j} (x : Word n) (h : foldTest i c x = 0) :
    IsRoot (finalPoly i c) (big j i x) := by
  let g := eval₂RingHom (embed j i) (alpha (j+i))
  have p (s : ℕ) : g (row j i s x) = big j i x ^ 2^s := power _ _ _ _
  have step (s : ℕ) : g (row j i (u*(s/u)) x) ^ 2^(s%u) = g (row j i s x) := by
    rw [p,p,← pow_mul,← pow_add,Nat.div_add_mod]
  rw [IsRoot.def,final_eval]
  change g (test i c x) = 0
  have eq : g (test i c x) = g (foldTest i c x) := by
    simp only [test,foldTest,map_sum,map_mul,map_prod,map_pow,step]
  rw [eq,h,map_zero]

private theorem interpolate {Y : Type} [Fintype Y] {r : ℕ} (v : Y → Fin r → K j)
    (small : Fintype.card Y < 2^r) :
    ∃ c : Word r → K j, c ≠ 0 ∧ ∀ y, value c (v y) = 0 := by
  have lt : Fintype.card (Y → K j) < Fintype.card (Word r → K j) := by
    rw [Fintype.card_fun,Fintype.card_fun,TV.card]
    apply Nat.pow_lt_pow_right _ small
    rw [Tower.card]
    exact Nat.one_lt_two_pow (degree_pos _).ne'
  let F := fun c : Word r → K j => fun y => value c (v y)
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt F lt
  refine ⟨a-b,sub_ne_zero.mpr ne,fun y => ?_⟩
  have eq : value a (v y) = value b (v y) := congrFun e y
  unfold value at eq ⊢
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,eq,sub_self]

/-- Few words hit the prescribed lists at more than h distinct evaluation points. -/
theorem folded_total {I : Type} [Fintype I] (z : I → K j) (inj : Function.Injective z)
    (D : I → Finset (Word (l*deg j)))
    (l0 : (∑ t, (D t).card) < 2^(u*l)) (f : n ≤ q i) (a : u*l*2^u*q i ≤ h)
    (hu : 0 < u) :
    (univ.filter fun x : Word n =>
      h < (univ.filter fun t => folded j i l u (z t) x ∈ D t).card).card ≤ 2^(u*l) := by
  let S := univ.biUnion D
  have small : Fintype.card S < 2^(u*l) := by
    rw [Fintype.card_coe]
    exact card_biUnion_le.trans_lt l0
  let expand (y : S) (t : Fin (u*l)) :=
    decode j l y.val ⟨t.val/u,Nat.div_lt_of_lt_mul t.isLt⟩ ^ 2^(t.val%u)
  obtain ⟨c,hc,vanish⟩ := interpolate expand small
  rw [← card_image_of_injective _ (distinct j f)]
  apply le_trans _ (degree i c)
  apply card_le_degree_of_subset_roots
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_val.mp hy)
  apply (mem_roots (nonzero i hc)).mpr
  apply fold_root
  by_contra hn
  let T := univ.filter fun t => folded j i l u (z t) x ∈ D t
  have count : (T.image z).card ≤ (foldTest i c x).natDegree := by
    apply card_le_degree_of_subset_roots
    intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_val.mp hw)
    rw [mem_roots hn,IsRoot.def]
    have hit : folded j i l u (z t) x ∈ S :=
      mem_biUnion.mpr ⟨t,mem_univ _,(mem_filter.mp ht).2⟩
    simpa only [expand,decode,folded,Strip.read,LinearEquiv.symm_apply_apply,value,foldTest,
      eval_finsetSum,eval_mul,eval_C,eval_prod,eval_pow] using vanish ⟨_,hit⟩
  rw [card_image_of_injective _ inj] at count
  exact (mem_filter.mp hx).2.not_ge (count.trans ((fold_degree i c x hu).trans a))

/-- A common per-list cap suffices for the two projections used below. -/
theorem folded_bound {I : Type} [Fintype I] (z : I → K j) (inj : Function.Injective z)
    (D : I → Finset (Word (l*deg j))) (b : ∀ t, (D t).card ≤ 2^k)
    (l0 : Fintype.card I*2^k < 2^(u*l)) (f : n ≤ q i) (a : u*l*2^u*q i ≤ h)
    (hu : 0 < u) :
    (univ.filter fun x : Word n =>
      h < (univ.filter fun t => folded j i l u (z t) x ∈ D t).card).card ≤ 2^(u*l) := by
  apply folded_total z inj D _ f a hu
  exact (sum_le_sum (s := univ) (fun t _ => b t)).trans_lt (by simpa using l0)

end PolylogExtractors.Vertex

end

/-! ## Choosing the height of a short read -/

section

namespace PolylogExtractors.Readout

theorem blocks (x : ℕ) {d : ℕ} (hd : 0 < d) :
    x ≤ ((x+d-1)/d)*d ∧ ((x+d-1)/d)*d < x+d := by
  rw [mul_comm _ d]
  have := Nat.mod_add_div (x+d-1) d
  have := Nat.mod_lt (x+d-1) hd
  omega

/-- A fixed logarithm for all requested lengths at most J. -/
@[expose] def sized (n v V J : ℕ) (hv : scale n ≤ v) : Depth :=
  ⟨n,v,Nat.clog 2 (max 1 ((J+V-1)/V)),hv⟩

theorem le_ratio {V : ℕ} (hp : 1 ≤ V) (J : ℕ) : J ≤ 2^readRatio V J * V := by
  refine (blocks J hp).1.trans (Nat.mul_le_mul_right _ ?_)
  refine (le_max_right 1 _).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans ?_)
  exact Nat.pow_le_pow_right (by decide) (by unfold readRatio; omega)

theorem ratio_le {V J n : ℕ} (hp : 1 ≤ V) (hj : J ≤ n) : readRatio V J ≤ scale n := by
  have hm : max 1 ((J+V-1)/V) ≤ max 1 (2*n) := by
    have h := (blocks J hp).2
    have hh : (J+V-1)/V ≤ J := by
      by_contra! hlt
      have := Nat.mul_le_mul_right V (show J+1 ≤ (J+V-1)/V by omega)
      rw [Nat.add_mul,one_mul] at this
      have := Nat.le_mul_of_pos_right J hp
      omega
    omega
  have h := Nat.clog_mono_right 2 hm
  unfold readRatio scale
  rcases lt_or_ge (2*n) 1 with hz|hz
  · rw [max_eq_left hz.le] at h
    have : Nat.clog 2 1 = 0 := by decide
    omega
  · rw [max_eq_right hz] at h
    omega

theorem sized_prog {X : Type} {m n v V J : X → ℕ} {f : X → ℕ → ℕ}
    (hv : ∀ x, scale (n x) ≤ v x)
    (hn : Small m f n) (he : Small m f v) (hu : Small m f V) (hj : Small m f J) :
    DepthProgram m f (fun x => sized (n x) (v x) (V x) (J x) (hv x)) := by
  let d := fun x => (J x+V x-1)/V x
  have h : Small m f d := ((hj.add hu).sub (.const 1)).div hu
  have hp : Small m f (fun x => max 1 (d x)) :=
    ((Small.const 1).add (h.sub (.const 1))).agree fun x => by omega
  exact ⟨hn, he, hp.clog (by decide)⟩

end PolylogExtractors.Readout

end

/-! ## Appending short reads with independent seeds -/

section

open Classical
namespace PolylogExtractors.Readout

/-- Add another block with its own retained seed. -/
@[expose] def extend {n p s j t : ℕ} (A : Word p → Word n → Word j)
    (E : Word s → Word n → Word t) (r : Word (p+s)) (x : Word n) :=
  Fin.append (A (window p 0 r) x) (E (window s p r) x)

end PolylogExtractors.Readout

end
