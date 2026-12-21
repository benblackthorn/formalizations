module

public import PEDenseReadDefs

public section
noncomputable section

/-! # Instantiating the linear reads and the sum seed -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

namespace Supply
variable {p : CellCase} (a : Supply) (b : Sized p a.C)

@[expose] def tail (τ : Word (last p)) (c : Word (span p a.C)) (x : Word p.n) :
    Word (tailBits p a.C) :=
  Shear.R (L p) (mid p a.C) (tailBits p a.C) τ (a.middle b c x)

theorem tail_add (τ : Word (last p)) (c : Word (span p a.C)) (x y : Word p.n) :
    a.tail b τ c (x+y) = a.tail b τ c x + a.tail b τ c y := by
  simp only [tail,(a.long_ok b).1,Shear.R_add]

theorem short_on {k : ℕ} (X : Word k ↪ Word p.n) :
    uniformError (fun σ x => a.label b σ (X x)) (p.small/4) (20*L p) :=
  Lengths.restrict X X.injective (E:=a.label b) (a.short_ok b).2

theorem side (X : Word p.k₁ ↪ Word p.n) :
    (restrict (a.label b) (a.tail b) X).Good p.u (20*L p) := by
  have ht := b.base
  have hs : scale (mid p a.C) ≤ L p := by
    have e : mid p a.C ≤ p.n := by
      have := b.x
      unfold mid credit
      omega
    apply le_trans _ (scale_le p b.four)
    unfold scale
    have := Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 e)
    omega
  have u := Shear.strong (u:=p.u) (p:=tailBits p a.C) hs (by omega) b.shear_room
  have v := Lengths.restrict X X.injective (E:=a.middle b) (a.long_ok b).2
  exact Side.ready (a.short_on b X) b.read_room.1 v b.read_room.2.2.1 u.2 le_rfl

@[expose] def box (R : ℕ) : SumRead p where
  s := early p
  e := last p
  g := span p a.C
  a := tailBits p a.C
  G := Seed.one R (d p)
  L := a.label b
  R := a.tail b
  len := b.len
  first := a.side b
  second := fun Y => a.short_on b Y
  addL := (a.short_ok b).1
  addR := a.tail_add b

end Supply

end PolylogExtractors.Dense.Cells

end

/-! ## Evaluation from the seven supplied parameters -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

namespace Supply
variable (a : Supply) {X : Type} {N₀ : X → ℕ} {v : X → ℕ → ℕ}
  {p : X → CellCase} (h : File N₀ v p) (b : ∀ x, Sized (p x) a.C)
  {u : (x : X) → Word (p x).n}

include h in
theorem eval (R : ℕ) (hu : Program N₀ v (fun x => number (u x))) (w : (x : X) → Word (p x).n) :
    Program N₀ v (fun x => number ((a.box (b x) R).run (u x,w x))) := by
  have hz := Seed.one_program R h.n h.seedBits (w:=u) hu
  have hs := hz.extract h.shortBits (.const 0)
  have ht := hz.extract h.extra h.shortBits
  have hg : Small N₀ v (fun x => span (p x) a.C) :=
    ((Small.const a.C).mul h.prob).mul (ratio_program h.prob h.x)
  let s (x) := Stagger.pieces (early (p x)) (last (p x)) (Seed.one R (d (p x)) (u x))
  let z (x) := a.label (b x) (s x).1 (u x)
  have hc : Program N₀ v (fun x => number (z x)) :=
    a.left.call (i:=fun x => (b x).short) h.n h.quarter h.prob hg
      (z:=fun x => (s x).1) (u:=u) hs hu
  have hm : Small N₀ v (fun x => credit (p x) a.C) :=
    (h.x.sub hg).sub ((Small.const 40).mul h.prec)
  have hm' : Small N₀ v (fun x => mid (p x) a.C) := hm.sub ((Small.const 8).mul h.prob)
  have hl : Small N₀ v (fun x => tailBits (p x) a.C) := (h.x.sub h.total).sub hg
  have h₀ := a.right.call (i:=fun x => (b x).long) h.n hm h.prob (z:=z) (u:=u) hc hu
  have h₁ := Shear.program h.prec hm' hl (τ:=fun x => (s x).2)
    (w:=fun x => a.middle (b x) (z x) (u x)) ht h₀
  exact (hz.concat (hc.concat h₁ hg) h.seedBits).relabel
    (m:=fun x => (p x).length .sum (p x).r) (fun x => (b x).len)

end Supply

end PolylogExtractors.Dense.Cells

end

/-! ## Uniformity on the original register list -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

theorem run {γ : ℝ} {G R : ℕ} (a : Supply) {X : Type} (p : X → CellCase)
    (h : ∀ x, Fits γ a.C G R (p x)) (u w : (x : X) → Word (p x).n) :
    Program (fun x => (p x).n)
      (fun x => registers (((p x).args ++ [(p x).r,(p x).H]) ++ [number (u x), number (w x)]))
      (fun x => number ((a.box (h x).shape R).run (u x,w x))) := by
  let N := fun x => (p x).n
  let v := fun x => registers (((p x).args ++ [(p x).r,(p x).H]) ++ [number (u x), number (w x)])
  have b := Bounded.self N
  have hl i := bounds (h i).shape.four
  have f : File N v p := by
    refine ⟨Small.reg 0 (fun _ => rfl) b, Small.reg 1 (fun _ => rfl) ?_,
      Small.reg 2 (fun _ => rfl) ?_, Small.reg 3 (fun _ => rfl) ?_,
      Small.reg 4 (fun _ => rfl) ?_, Small.reg 5 (fun _ => rfl) ?_,
      Small.reg 6 (fun _ => rfl) ?_⟩
    · exact b.of_le fun i => (h i).shape.x
    · exact b.of_le fun i => (h i).shape.y
    · exact b.of_le fun i => (hl i).1.trans (h i).bounds
    · exact b.of_le fun i => (hl i).2.1.trans (h i).bounds
    · exact b.of_le fun i => (hl i).2.2.1.trans (h i).bounds
    exact b.of_le fun i => (Nat.le_succ _).trans ((hl i).2.2.2.trans (h i).bounds)
  have l : Program N v (fun x => number (u x)) := .reg 7 (fun _ => rfl) (b.word u)
  exact a.eval f (fun x => (h x).shape) R (u:=u) l w

end PolylogExtractors.Dense.Cells

end

/-! ## The disclosed fiber has one member, including at addresses with a rejection flag -/

section

namespace PolylogExtractors.Dense.Cells
open Finset Classical JointCells Ordered

variable {p : CellCase} {q : Frame p .sum} {t R G k j : ℕ}

structure Room (q : Frame p .sum) (t R G k : ℕ) : Prop where
  good : Cost q.key R G p.k₁ k
  seed : q.G = Seed.one R q.key.d
  width : q.g+t+(k+q.key.a) ≤ p.k₂
  alone : ∀ s b y, q.snd s b y = {y}
  rank : p.ρ = q.key.ρ
  order : p.H ≤ q.key.R
  small : p.u + p.r ≤ p.small
  kH : 4 ≤ p.H
  big : p.precision ≤ q.key.d
  strength : 10*p.H*q.key.d ≤ q.key.a

theorem Room.address (h : Room q t R G k) (A : Obs p) (w : p.Row .sum → ℝ)
    (s : q.Key) (o : Word p.u) (l : Fin (j+1)) (a : q.ListAt j) (v : Fin q.U)
    (x : Word p.k₁) (y : Word p.k₂) :
    q.ticket A w s o l a v (x,y) =
      probe (p:=q.key) (Seed.one R q.key.d) q.X q.Y s l (q.getX s a (q.right s y))
        (fun _ => id) A o (q.loadX s a v (q.right s y)) (q.loadY s a v w o 0) x y := by
  have live : q.loadY s a v w o (q.left s x) y = q.loadY s a v w o 0 y := by
    let B (S : Finset (Word p.k₂)) := if (v.val+1)*S.card ≤ q.U ∧
        ∀ i, (slots q.U S).live (a i).2 then w (p.tag .sum y,o) else 0
    exact congrArg B ((h.alone s (q.left s x) y).trans (h.alone s 0 y).symm)
  simp only [Frame.ticket,probe,live,h.seed]
  by_cases e : q.loadY s a v w o 0 y = 0
  · simp [e]
  have he (i : Fin j) : q.getY s a (q.left s x) i y = y := by
    have hh : ∀ i, (slots q.U (q.snd s (q.left s x) y)).live (a i).2 := by
      by_contra h'
      exact e (by rw [←live,Frame.loadY,ite_eq_right (fun h => h' h.2)])
    have hy : q.getY s a (q.left s x) i y ∈ q.snd s (q.left s x) y := live_member _ _ (hh i)
    rwa [h.alone,mem_singleton] at hy
  simp only [he,id_eq]

end PolylogExtractors.Dense.Cells

end

/-! ## The labels on the dense side pay for all conditioning -/

section

namespace PolylogExtractors.Dense.Cells
open Finset Classical JointCells Ordered

variable {p : CellCase} {q : Frame p .sum} {t R G k j : ℕ}
  {A : Obs p} {w : p.Row .sum → ℝ} {c : Word p.k₂ → Word t}

theorem Room.ticket (h : Room q t R G k) (hj : j ≤ p.H) (hw : Weight w)
    (s : q.Key) (o : Word p.u) (l : Fin (j+1)) (z : q.ListAt j) (v : Fin q.U)
    (ho : OnParts c A p.ρ) :
    |avg (q.ticket A w s o l z v)| ≤ 3*(1/(2:ℝ)^q.key.a) := by
  let cl (y) := (q.right s y,c y)
  have hc : Fintype.card (Word q.g × Word t)*2^(k+q.key.a) ≤ 2^p.k₂ := by
    simpa [Word,ZMod.card,pow_add,mul_assoc] using
      Nat.pow_le_pow_right (by decide : 0 < 2) h.width
  have he : (0:ℝ) ≤ 1/2^q.key.a := by positivity
  rw [Avg.product]
  refine le_trans (disclose cl (fun x y => q.ticket A w s o l z v (x,y)) hc ?_ he ?_)
    (by linarith)
  · intro x y
    dsimp only
    rw [h.address,probe]
    split
    · rw [abs_mul,abs_mul]
      have hh := (mul_le_of_le_one_left (abs_nonneg _)
        (q.loadX_ok s z v (q.right s y) x)).trans (q.loadY_ok s z v hw o 0 y)
      exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (diff_le ..)
    simp
  rintro ⟨b,i⟩ η hη e
  have hA : Level (fun x y => A x y = o) {y | c y = i} q.key.ρ := h.rank ▸ ho i o
  have H := probe_bound h.good (hj.trans h.order) q.X.injective q.Y.injective s l
    (q.getX s z b) o (full le_rfl) hη (q.loadX_ok s z v b) (q.loadY_ok s z v hw o 0)
    hA (fun y hy => congrArg Prod.snd (e y hy))
  refine le_trans (le_of_eq ?_) H
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hy : η y = 0
  · simp [hy]
  have eb : q.right s y = b := congrArg Prod.fst (e y hy)
  rw [h.address,eb]

end PolylogExtractors.Dense.Cells

end
