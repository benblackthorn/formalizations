module

public import PEInterpolation

public section
noncomputable section

/-! # A one-bit estimate with arbitrary bounded advice -/

section

open Classical

namespace PolylogExtractors

namespace Bit

open Finset

variable {X I S : Type} [Fintype X] [Fintype I] [Fintype S] [Nonempty S]
  {τ : ℝ} {n k p s v : ℕ}

/-- Real sign of a bit. -/
@[expose] def phase (b : ZMod 2) : ℝ := sign (b = 0)

theorem cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  exact this b

theorem product (a b : ZMod 2) : phase a * phase b = phase (a+b) := by
  have e : (1:ZMod 2) + 1 = 0 := by decide
  rcases cases a with rfl|rfl <;> rcases cases b with rfl|rfl <;>
    simp [phase,sign,e]

theorem same (a : ZMod 2) : phase a * phase a = 1 := by
  unfold phase sign
  split <;> simp

end Bit
end PolylogExtractors

end

/-! ## Tables with adaptive entries and a finite scan -/

section

open Classical

namespace PolylogExtractors

variable {X Y Z : Type} {n f g h r : X → ℕ} {m : Y → ℕ}
  {v : X → ℕ → ℕ} {w : Y → ℕ → ℕ} {π : Y → X}

namespace Place

variable {b r k : ℕ} {a : ℕ → ℕ → ℕ}

/-- Last acceptable index in a prefix, defaulting to zero. -/
@[expose] def pick (ok : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if ok k = 0 then k else pick ok k

theorem picked (ok : ℕ → ℕ) (r : ℕ) : pick ok r ≤ r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pick]; split <;> omega

theorem pick_lt (ok : ℕ → ℕ) (h : 0 < r) : pick ok r < r := by
  cases r with
  | zero => omega
  | succ r =>
    have := picked ok r
    rw [pick]
    split <;> omega

theorem accepts {ok : ℕ → ℕ} (h : ∃ i < r, ok i = 0) : ok (pick ok r) = 0 := by
  induction r with
  | zero => simp at h
  | succ r ih =>
    rw [pick]
    split
    · assumption
    · next he =>
      obtain ⟨i,hi,h⟩ := h
      exact ih ⟨i,lt_of_le_of_ne (Nat.le_of_lt_succ hi) (by rintro rfl; contradiction),h⟩

end Place

namespace Program

/-- Enumerate all indices of a bounded range. -/
theorem scan (a : Small n v r) {ok : X → ℕ → ℕ}
    (p : Program (fun z : Steps r => n z.1) (indexed v r) fun z => ok z.1 z.2.val) :
    Small n v (fun x => Place.pick (ok x) (r x)) := by
  let s := fun x => Place.pick (ok x)
  have b : Space n r s := .poly a.b fun x j hj => (Place.picked _ _).trans hj
  refine ⟨loop s a.p a.b (.const 0) b ?_,a.b.of_le fun _ => Place.picked _ _⟩
  exact ((p.inLoop s).branch (a.step s).p (state b)).agree fun z =>
    (Place.pick.eq_2 _ _).symm

end Program

end PolylogExtractors

end

/-! ## Extraction with one seed and a single weak design -/

section

open Classical

namespace PolylogExtractors

namespace Bit

open Finset

variable {X I S : Type} [Fintype X] [Fintype I] [Fintype S] [Nonempty S]
  {τ : ℝ} {n k p s v : ℕ}


variable {A : ℕ}

theorem fair_avg (f : Word s → ℝ) : ∑ r, fair s r * f r = avg f := by
  simp only [fair, ← mul_sum, avg, TV.card_real]
  ring

end Bit
end PolylogExtractors

end

/-! ## A one-bit code from two field elements -/

section

open Classical

namespace PolylogExtractors

namespace Bit

open Finset

variable {X I S : Type} [Fintype X] [Fintype I] [Fintype S] [Nonempty S]
  {τ : ℝ} {n k p s v : ℕ}

open Tower

variable {j : ℕ}

/-- Index of the constant coefficient. -/
@[expose] def firstIndex (j : ℕ) : Fin (deg j) := ⟨0,degree_pos j⟩

/-- A fixed nonzero binary functional. -/
@[expose] def scalar (x : K j) := bits j x (firstIndex j)

theorem scalar_add (x y : K j) : scalar (x+y) = scalar x + scalar y := by
  simp [scalar]

theorem scalar_one (j : ℕ) : scalar (1 : K j) = 1 := by
  have e := coordinate 0 (degree_pos j) (firstIndex j)
  simpa [scalar,firstIndex] using e

theorem cancellation (j : ℕ) : avg (fun x : K j => phase (scalar x)) = 0 := by
  have h (x : K j) : phase (scalar (x+1)) = -phase (scalar x) := by
    rw [scalar_add,scalar_one, ← product]
    simp [phase,sign]
  have e : avg (fun x : K j => phase (scalar (x+1))) = avg (fun x : K j => phase (scalar x)) :=
    Avg.reindex (Equiv.addRight 1) (fun x : K j => phase (scalar x))
  simp only [h,avg,Finset.sum_neg_distrib,neg_div] at e
  unfold avg
  linarith

theorem scalar_mean (a : K j) : avg (fun c => phase (scalar (c*a))) =
    if a = 0 then 1 else 0 := by
  by_cases ha : a = 0
  · simp [ha,scalar,phase,sign,Avg.const]
  rw [ite_eq_right ha]
  exact (Avg.reindex (Equiv.mulRight₀ a ha) (fun x => phase (scalar x))).trans
    (cancellation j)

/-- One bit. The seed is divided into two consecutive words. -/
@[expose] def code (j : ℕ) (r : Word (deg j + deg j)) (x : Word n) :=
  let a := (bits j).symm (fun i => r (i.castAdd (deg j)))
  let c := (bits j).symm (fun i => r (i.natAdd (deg j)))
  scalar (c * point x a)

theorem linear (j : ℕ) (r : Word (deg j + deg j)) (x y : Word n) :
    code j r (x+y) = code j r x + code j r y := by
  simp only [code,point_add,mul_add,scalar_add]

theorem pair_avg (j : ℕ) (f : Word (deg j + deg j) → ℝ) :
    avg f = avg (fun a : K j => avg (fun c : K j =>
      f (Fin.append (bits j a) (bits j c)))) := by
  let e := (Equiv.prodCongr (bits j).toEquiv (bits j).toEquiv).trans
    (Fin.appendEquiv (deg j) (deg j))
  rw [← Avg.reindex e,Avg.product]
  rfl

end Bit
end PolylogExtractors

end

/-! ## Computing every output bit from the weak design -/

section

open Classical

namespace PolylogExtractors

variable {X Y Z : Type} {n f g h r : X → ℕ} {m : Y → ℕ}
  {v : X → ℕ → ℕ} {w : Y → ℕ → ℕ} {π : Y → X}

open Tower

variable {j : X → ℕ} {a b : (x : X) → K (j x)}


namespace Program

theorem pickWord {w : (x : X) → Word (f x)}
    (u : Program n v (fun x => number (w x))) (size : Small n v r)
    (i : (x : X) → Fin (r x) → Fin (f x))
    (p : Small (fun z : Steps r => n z.1) (indexed v r)
      (fun z => (i z.1 z.2).val)) :
    Program n v (fun x => number (fun a => w x (i x a))) :=
  bits size (a := fun x a => w x (i x a)) ((u.ix r).bit (i := fun z => i z.1 z.2) p)

theorem toField {w : (x : X) → Word (deg (j x))}
    (u : Program n v (fun x => number (w x))) :
    Program n v (fun x => encoded ((Tower.bits _).symm (w x))) :=
  u.agree fun _ => by simp [encoded]

theorem code {s : (x : X) → Word (deg (j x) + deg (j x))}
    {y : (x : X) → Word (r x)} (w : Small n v (fun x => q (j x))) (l : Small n v r)
    (u : Program n v (fun x => number (s x))) (z : Program n v (fun x => number (y x))) :
    Program n v (fun x => (Bit.code (j x) (s x) (y x)).val) := by
  let d := fun x => deg (j x)
  have e := w.degree
  have p := u.pickWord e (fun x i => i.castAdd (d x)) e.index
  have p' := u.pickWord e (fun x i => i.natAdd (d x)) ((e.ix d).add e.index)
  have a := pointK w l (toField (j := j) p) z
  have b := mulK w (toField (j := j) p') a
  exact b.fieldBit (i := fun x => Bit.firstIndex (j x)) (Small.const 0)

end Program

end PolylogExtractors

end

/-! ## Evaluation on complete or partially used blocks -/

section

open Classical

namespace PolylogExtractors

variable {X Y Z : Type} {n f g h r : X → ℕ} {m : Y → ℕ}
  {v : X → ℕ → ℕ} {w : Y → ℕ → ℕ} {π : Y → X}

open Tower

variable {j : X → ℕ} {a b : (x : X) → K (j x)}

namespace Program

variable {L M : X → ℕ} {z : (x : X) → Word (f x)}

theorem cellK (h : Small n v (fun x => q (j x))) (a : Small n v L)
    (c : Small n v g) (i : Small n v r) (y : Program n v (fun x => number (z x))) :
    Program n v (fun x => encoded (Interp.cell (j x) (L x) (z x) (g x) (r x))) :=
  toField (j := j) (y.extract h.degree ((h.degree.mul c).add (a.mul i)))

theorem layer (h : Small n v (fun x => q (j x))) (a : Small n v L)
    (c : Small n v g) (m : Small n v M) (y : Program n v (fun x => number (z x)))
    (b₁ : Program n v (fun x => encoded (b x))) :
    Program n v (fun x => encoded (Interp.run (M x) (L x) (z x) (g x) (b x))) := by
  unfold Interp.run
  let t := m.add (.const 1)
  let u := fun x => M x+1
  apply sumK h.degree t
  exact mulK (j := fun z : Steps u => j z.1) (h.ix u)
    (cellK (j := fun z : Steps u => j z.1) (h.ix u) (a.ix u) (c.ix u) t.index (y.ix u))
    (powK (j := fun z : Steps u => j z.1) (h.ix u) (b₁.ix u) t.index)

theorem interpolate {key : (x : X) → Word (deg (j x))}
    (h : Small n v (fun x => q (j x))) (a : Small n v L)
    (m : Small n v M) (w : Small n v r)
    (k : Program n v (fun x => number (key x))) (y : Program n v (fun x => number (z x))) :
    Program n v (fun x => number (Interp.family (j x) (M x) (L x) (r x) (key x) (z x))) := by
  apply bits w
  have t := layer (j := fun z : Steps r => j z.1) (h.ix r) (a.ix r)
    (w.index.div (h.degree.ix r)) (m.ix r) (y.ix r) ((toField (j := j) k).ix r)
  exact t.fieldBit (i := fun z => ⟨z.2.val % deg (j z.1),Nat.mod_lt _ (degree_pos _)⟩)
    (w.index.mod (h.degree.ix r))

end Program

end PolylogExtractors

end

/-! ## Charging exceptional values before refining a partition -/

section

open Classical

namespace PolylogExtractors

namespace Shift

open Finset

variable {X Y Z : Type} {A : Finset X} {u : X → ℝ} {e δ : ℝ}

variable [AddCommGroup X] {W : AddSubgroup X}

theorem Rich.mass {m : ℕ} {f : X → Y} [Finite Y] [Nonempty Y]
    (r : Rich W f m) (a : Stable A W) (T : Finset Y)
    (fee : (2:ℝ)^m * T.card ≤ Nat.card Y * δ) :
    ((A.filter fun x => f x ∈ T).card:ℝ) ≤ A.card * δ := by
  have t := r _ a T
  have d := mul_le_mul_of_nonneg_left fee (Nat.cast_nonneg A.card : (0:ℝ) ≤ _)
  have y : (0:ℝ) < Nat.card Y := by exact_mod_cast Nat.card_pos
  apply le_of_mul_le_mul_right _ y
  refine le_trans ?_ (le_trans d ?_)
  · exact_mod_cast t
  exact le_of_eq (by ring)

end Shift

end PolylogExtractors

end

/-! ## Uniformity and correctness of the linear extractor -/

section

open Classical

namespace PolylogExtractors

variable {X Y Z : Type} {n f g h r : X → ℕ} {m : Y → ℕ}
  {v : X → ℕ → ℕ} {w : Y → ℕ → ℕ} {π : Y → X}

theorem Program.reg (i : ℕ) (e : ∀ x, v x i = f x) (b : Fits n f) : Program n v f := by
  have t := funext e
  rw [← t] at b ⊢
  exact .load (.const i) b

theorem Small.reg (i : ℕ) (e : ∀ x, v x i = f x) (b : Bounded n f) :
    Small n v f := ⟨Program.reg i e b.fits,b⟩

end PolylogExtractors

end
