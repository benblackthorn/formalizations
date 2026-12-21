module

public import PEDenseHashEstimate

public section
noncomputable section

/-! # The triple sum and unrestricted rates on flat supports -/

section

namespace PolylogExtractors.Dense.Hashing
open Classical Finset JointCells JointCells.Layout

variable {γ : ℝ} {G R C : ℕ} {p : HashJob}

theorem dense_rate (hγ : 0 < γ) (Y : Word p.k₂ → Word p.n) (h : p.large γ Y) :
    ∃ Δ : ℕ, (1/2+γ)*p.n + Δ ≤ p.k₂ ∧ Triple Y Δ := by
  rcases h with h|h
  · refine ⟨p.n-p.k₂,?_,?_⟩
    · by_cases h₂ : p.k₂ ≤ p.n
      · rw [Nat.cast_sub h₂]
        linarith only [h,mul_nonneg hγ.le (Nat.cast_nonneg (α:=ℝ) p.n)]
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge h₂)]
      push_cast
      linarith only [h,Nat.cast_nonneg (α:=ℝ) p.n]
    unfold Triple
    refine (Finset.card_le_univ _).trans ?_
    rw [TV.card]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact h

theorem flip {n k m : ℕ} {ι : Type} [Fintype ι] (g : Word n → Word k → ι)
    (f : Word n → Word k → Word m) :
    distance (fair n) (fair k) (fun _ _ => 1) g f =
    distance (fair k) (fair n) (fun _ _ => 1) (fun y x => g x y) (fun y x => f x y) := by
  unfold distance
  congr 1
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [mul_comm (fair n x) (fair k y)]

theorem law (a : LongRead C) (h : Fits γ C G R p) (m : Mode) (hγ : 0 < γ) :
    hashWorks γ p m ((build h.shape m a).run R) := by
  have small : p.u+p.r ≤ p.rev.small := by
    have b := h.shape.small
    change nameBits p.rev C + p.u + p.r ≤ _ at b
    omega
  refine ⟨?_,?_⟩
  · change p.u+p.r ≤ min p.k₂ p.k₁ at small
    rwa [Context.small,min_comm]
  intro X Y A c hY ho e he hr
  obtain ⟨Δ,hΔ,htr⟩ := dense_rate (p:=p) hγ Y hY
  rw [flip]
  have d : 2*p.rev.precision ≤ nameBits p.rev C := by
    refine le_trans ?_ Sized.wide
    unfold V L
    omega
  have v : p.k₂ ≤ yEnt p.rev C m - 8*V p.rev + slack p.rev C := by
    rw [yEnt,Nat.add_sub_cancel]
    exact Sized.shortfall (p:=p.rev) (C:=C) m
  exact (build h.shape m a).estimate R X Y (A:=fun y x => A x y)
    rfl small d h.tests (h.loss Δ hΔ) v htr ho he hr

end PolylogExtractors.Dense.Hashing

end

/-! ## The seed with its low-bit reset as one program -/

section

namespace PolylogExtractors.Dense.Hashing
open Classical

variable {I : Type} {N : I → ℕ} {v : I → ℕ → ℕ} {n d B : I → ℕ}

theorem raw_program (R : ℕ) (m : Mode) (hn : Small N v n) (hd : Small N v d)
    {x y : (i : I) → Word (n i)} (hx : Program N v (fun i => number (x i)))
    (hy : Program N v (fun i => number (y i))) :
    Program N v (fun i => number (raw R (d i) m (x i) (y i))) := by
  cases m
  · exact Seed.pairs_program R hn (hd.add hd) hx hy
  exact Seed.one_program R hn (hd.add hd) (Program.binarySum hn hx hy)

theorem draw_program (h : Small N v B) (l : Small N v d)
    {z : (i : I) → Word (d i+d i)} (w : Program N v (fun i => number (z i))) :
    Program N v (fun i => number (draw (B i) (z i))) := by
  let q i := Stagger.pieces (d i) (d i) (z i)
  have a : Program N v (fun i => number (q i).1) := w.extract l (.const 0)
  have b : Program N v (fun i => number (q i).2) := w.extract l l
  have u : Program N v (fun i => number (JointChanges.Plan.reset (q i).1)) :=
    (a.sub (a.mod (.const 2))).agree fun _ => (JointChanges.Plan.reset_value _).symm
  refine ((b.mod ((Small.const 10).mul h).shift).branch u a).agree fun i => ?_
  unfold draw
  dsimp only [q]
  split <;> rfl

end PolylogExtractors.Dense.Hashing

end

/-! ## Computing the name and both reads uniformly -/

section

namespace PolylogExtractors.Dense.Hashing
open JointCells JointCells.Layout

variable {I : Type} {N : I → ℕ} {v : I → ℕ → ℕ} {p : I → CellCase}
  {C : ℕ} (a : LongRead C) (h : File N v p)

include h in
theorem program (b : ∀ i, Sized (p i) C) (R : ℕ) (m : Mode)
    {u w : (i : I) → Word (p i).n} (x : Program N v (fun i => number (u i)))
    (y : Program N v (fun i => number (w i))) :
    Program N v (fun i => number ((build (b i) m a).run R (u i,w i))) := by
  have hd : Small N v (fun i => nameBits (p i) C) :=
    ((Small.const (C+100)).mul h.prob).mul (ratio_program h.prob h.n)
  have hs : Small N v (fun i => slack (p i) C) := (hd.add h.u).add h.r
  have hl : Small N v (fun i => yBits (p i) C m) := by
    cases m
    · exact h.x.sub (hs.div (.const 2))
    exact h.x.sub hs
  have ht : Small N v (fun i => xBits (p i) C m) := by
    cases m
    · exact h.y.sub (hs.sub (hs.div (.const 2)))
    exact .const 0
  let z i := draw (base (p i)) (raw R (nameBits (p i) C) m (u i) (w i))
  let input i := if m = .sum then u i else w i
  have hi : Program N v (fun i => number (input i)) := by cases m <;> [exact y;exact x]
  have hz : Program N v (fun i => number (z i)) :=
    draw_program ((h.n.scale.add h.u).add h.r) hd (raw_program R m h.n hd x y)
  have pad := (Small.const 8).mul h.prob
  have l := a.call (i:=fun i => (b i).dense m) h.n (hl.add pad) h.prob (z:=z) (u:=input) hz hi
  have t := a.call (i:=fun i => (b i).short m) h.n (ht.add pad) h.prob (z:=z) (u:=u) hz x
  exact (hz.concat (l.concat t ((hl.add pad).sub pad)) hd).relabel
    (m:=fun i => (p i).length m (p i).r) (fun i => (build (b i) m a).len)

end PolylogExtractors.Dense.Hashing

end

/-! ## The call on the six public parameters -/

section

namespace PolylogExtractors.Dense.Hashing
open JointCells JointCells.Layout

theorem run {γ : ℝ} {G R C : ℕ} (a : LongRead C) {I : Type} (p : I → HashJob)
    (h : ∀ x, Fits γ C G R (p x)) (m : Mode) (u w : (x : I) → Word (p x).n) :
    Program (fun x => (p x).n)
      (fun x => registers (((p x).args ++ [(p x).r]) ++ [number (u x), number (w x)]))
      (fun x => number ((build (h x).shape m a).run R (u x,w x))) := by
  let N := fun x => (p x).n
  let v := fun x => registers (((p x).args ++ [(p x).r]) ++ [number (u x), number (w x)])
  have b := Bounded.self N
  have e i := (charge (p i)).trans (h i).width
  unfold HashJob.B at e
  have f : File N v (fun x => (p x).rev) := by
    refine ⟨Small.reg 0 (fun _ => rfl) b, Small.reg 2 (fun _ => rfl) ?_,
      Small.reg 1 (fun _ => rfl) ?_, Small.reg 3 (fun _ => rfl) ?_,
      Small.reg 4 (fun _ => rfl) ?_, Small.reg 5 (fun _ => rfl) ?_, Small.const 4⟩
    · exact b.of_le fun i => (h i).shape.y
    · exact b.of_le fun i => (h i).shape.x
    · exact b.of_le (f:=fun i => (p i).u) fun i => by unfold N; have := e i; omega
    · exact b.of_le (f:=fun i => (p i).ρ) fun i => by unfold N; have := e i; omega
    exact b.of_le (f:=fun i => (p i).r) fun i => by unfold N; have := e i; omega
  have x : Program N v (fun i => number (u i)) := .reg 6 (fun _ => rfl) (b.word u)
  have y : Program N v (fun i => number (w i)) := .reg 7 (fun _ => rfl) (b.word w)
  exact program a f (fun i => (h i).shape) R m (u:=u) (w:=w) x y

end PolylogExtractors.Dense.Hashing

end

/-! ## Hashing under either dense-input hypothesis -/

section

namespace PolylogExtractors.Dense
open Classical

theorem dense_hash {γ : ℝ} (hγ : 0 < γ) : hash γ := by
  obtain ⟨a⟩ := Cells.supplied staggered_reads
  obtain ⟨G,h⟩ := margins hγ
  have hg := h.big
  obtain ⟨R,n₀,hs⟩ := Binary.size G (by omega)
  let B := Hashing.threshold a.C G R n₀
  have pos : 1 ≤ B := Nat.le_add_left _ _
  let f (i : hashDomain γ B) := Hashing.fits (C:=a.C) h hs i
  refine ⟨B,pos,fun m => ⟨fun i => (Hashing.build (f i).shape m a.right).run R,
    fun i => Hashing.law a.right (f i) m hγ,?_⟩⟩
  exact Hashing.run (I:=Calls (fun i : hashDomain γ B => i.val.n)) a.right (fun z => z.1.val)
    (fun z => f z.1) m (fun z => z.2.1) (fun z => z.2.2)

end PolylogExtractors.Dense

end

/-! ## One dense-hash program per mode for the two rate hypotheses -/

section

namespace PolylogExtractors.Density
open Classical Finset PolylogExtractors.Dense JointCells Maximum

variable {γ : ℝ} {C : ℕ}

theorem half {p : HashJob} (h : rates γ p) : (1/2+γ)*p.n ≤ p.k₂ := by
  rcases h with h|h <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) p.n]

@[expose] def extend (i : HashCases γ (2*C)) : hashDomain γ C :=
  ⟨i.val,i.property.1,i.property.2.1,i.property.2.2.1,
    half (p:=i.val) i.property.2.2.2.1,
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left C (by decide : 0 < 2))).trans
      i.property.2.2.2.2⟩

theorem room (hc : 1 ≤ C) (i : HashCases γ (2*C)) (o : i.val.k₁ ≤ i.val.k₂) :
    i.val.u+i.val.r+24 ≤ i.val.small := by
  have v : i.val.B ≤ i.val.charge :=
    (Nat.le_mul_of_pos_right _ (show 0 < readRatio i.val.B i.val.n by
      unfold readRatio;omega)).trans (Nat.le_add_right _ _)
  have e : 2*i.val.B ≤ i.val.k₁ :=
    (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hc) v).trans i.property.2.2.2.2
  unfold HashJob.B scale at e
  unfold Context.small
  omega

theorem hash (h : 0 < γ) : Hash γ := by
  obtain ⟨C,hc,s⟩ := dense_hash h
  refine ⟨2*C,by omega,?_⟩
  intro m
  obtain ⟨F,w,r⟩ := s m
  refine ⟨fun i => F (extend i),?_,?_⟩
  · intro i
    obtain ⟨_,a,b,u,_⟩ := i.property
    have o := ordered h a (half (p:=i.val) u)
    have v := room hc i o
    exact ⟨v,retains (w (extend i)),tight m a b o u v⟩
  exact r.lift (fun z : Calls (fun i : HashCases γ (2*C) => i.val.n) => ⟨extend z.1,z.2⟩)
    0 (.self _) (fun _ _ => rfl)

end PolylogExtractors.Density

end

/-! ## Sharp lengths, profile and matching dense-input converses -/

section

namespace PolylogExtractors.Density
open Classical

/-- The dense disclosed-input and hashing theorems, for all constant gaps. -/
theorem result : Claims :=
  ⟨fun _ h _ => ⟨length h,curve h⟩,fun _ h _ => hash h⟩

end PolylogExtractors.Density

end

/-! ## Reciprocal comparisons on a rational piece -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Spectrum Polynomial Finset Classical Tables

variable {U Y I : Type} [Fintype U] [Fintype Y] [Fintype I] [DecidableEq I]
  {n h k d R G A m D : ℕ} {μ : U → ℝ} {η : Y → ℝ} {S : Set (Word n)}

theorem many_bias {a : U → Word n} {b : Y → Word n} {F : I → U → Word n}
    {g : I → Word n → Word n} (ha : Function.Injective a) (hb : Function.Injective b)
    (hg : ∀ i, RationalOn (menu n R) D S (g i)) (hy : ∀ y, η y ≠ 0 → b y ∈ S)
    (hμ : Source μ h) (hη : Source η k)
    (hB : Budget n (menu n R).len h k A G) (hd : d ≤ n)
    (hr : Poles.Room (menu n R) D m) (hm : Fintype.card I * Poles.limit D < m)
    (hs : (Fintype.card I+1)*m*D*m ≤ n^8) :
    Bias (fun x y => if ∀ j, F j x+g j (b y) ≠ a x+b y then μ x * η y else 0)
      (fun x y => pack (many R d D m (a x+b y))
        (fun j => many R d D m (F j x+g j (b y)))) none
      (1/(2:ℝ)^A + Fintype.card I*((D:ℝ)+1)/2^k) := by
  let v := menu n R
  have hv := menu_large n R
  have hi : Function.Injective (embed (n:=n) v) := embed_inj hv
  choose K' hdeg hreg using hg
  let K (x : U) (j : I) := (K' j).clean.plus (embed v (F j x))
  let f (x : U) (y : Y) (j : I) := embed v (F j x+g j (b y))
  have hc : Chart D K f (embed v ∘ b) η := by
    refine ⟨fun x j => Term.plus_deg (Term.clean_deg (hdeg j)) _,
      fun x j => (K' j).cleaned.plus _,?_⟩
    intro x j y he
    obtain ⟨hr',hv'⟩ := hreg j (b y) (hy y he)
    refine ⟨Term.clean_regular hr',?_⟩
    unfold f K
    rw [Function.comp_apply,Term.plus_val (Term.clean_regular hr'),Term.clean_val hr',hv',
      add_comm,embed_add]
  have e (x : U) (y : Y) :
      gate (embed v ∘ a) (embed v ∘ b) f x y ↔ ∀ j, F j x+g j (b y) ≠ a x+b y := by
    unfold gate f
    simp only [Function.comp_apply,← embed_add,hi.eq_iff,ne_eq]
  have he := hc.rational (hi.comp hb) (hi.comp ha) hμ hη hr.inject hr.sparse
    hr.positive hm hB (hd.trans hv) hs
  simp_rw [e] at he
  refine transfer he ?_
  intro x y _
  funext j
  cases j <;> simp only [record,pack,readout,Function.comp_apply,many,shifted,f,v,embed_add]

end PolylogExtractors.Dense.Seed

end

/-! ## Dense-input sum extraction with a finite list of rational changes -/

section

namespace PolylogExtractors.Expanded
open Classical Finset PolylogExtractors.Dense Dense.Binary

open JointChanges (Plan)

/-- The second input is disclosed, with its true joint observation and the reports.
The field and program are fixed before choosing the inputs or their partition. -/
@[expose] def robust (γ : ℝ) (R D : ℕ) (v : ListCase) {l : ℕ}
    (F : Word v.n × Word v.n → Word l) : Prop :=
  ∀ k : ℕ, (1/2+γ)*v.n ≤ k → ∀ μ ν, Source μ v.k → Source ν k →
  ∀ (c : Word v.n → Word (width γ v.n)) (A : Word v.n → Word v.n → Word v.obs),
    OnParts c A v.ρ → ∀ f g : Changes v.n v.t,
    (∀ i j, Dense.Seed.RationalOn (menu v.n R) D {y | c y = i} (g j)) →
    distance μ ν (fun _ _ => 1) (fun x y => (y,A x y,reports .sum f g F x y))
      (fun x y => F (read .sum x y)) ≤ v.eps

end PolylogExtractors.Expanded

end

/-! ## The common budget for all changed words on one dense part -/

section

namespace PolylogExtractors.Expanded
open Classical Finset PolylogExtractors.Dense Dense.Binary
open JointChanges (Plan)

/-- Output expansion, two observation levels and one bit for the exceptional pairs. -/
abbrev tested (p : Plan) := (p.need.R+1)*p.e + 2*p.ρ + p.a₀

structure Budget (p : Plan) (R G D m k : ℕ) : Prop where
  power : RatTest.Budget p.n (menu p.n R).len (p.m/4) k (tested p+1) G
  width : p.e ≤ p.n
  room : Poles.Room (menu p.n R) D m
  points : p.need.R * Poles.limit D < m
  degree : (p.need.R+1)*m*D*m ≤ p.n^8
  tails : p.need.R*(D+1)*2^(tested p+1) ≤ 2^k

variable {p : Plan} {R G D m k j : ℕ}

theorem Budget.loss (h : Budget p R G D m k) (hj : j ≤ p.need.R) :
    1/(2:ℝ)^(tested p+1)+j*((D:ℝ)+1)/2^k ≤ 1/2^(tested p) := by
  have u : (j:ℝ)*((D:ℝ)+1)/2^k ≤ 1/2^(tested p+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast le_trans (Nat.mul_le_mul_right (2^(tested p+1))
      (Nat.mul_le_mul_right (D+1) hj)) h.tails
  apply le_trans (add_le_add le_rfl u)
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem identity (v : View) {n : ℕ} (S : Set (Word n)) (hd : 1 ≤ D) :
    Dense.Seed.RationalOn v D S id := by
  refine ⟨⟨Polynomial.X,1,one_ne_zero⟩,?_,?_⟩
  · simp only [RatTest.Term.Deg,Polynomial.natDegree_X,Polynomial.natDegree_one]
    exact ⟨hd, Nat.zero_le _⟩
  intro y _
  simp [RatTest.Term.Regular,RatTest.Term.val]

end PolylogExtractors.Expanded

end
