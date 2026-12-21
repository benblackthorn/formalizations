module

public import PEBookResults
public import PECount
public import PEDenseHashEstimate

public section
noncomputable section

/-! # Recovering all output bits, including high zeros -/

namespace PolylogExtractors.Output

variable {I : Type} {n m : I → ℕ} {args : I → List ℕ}

/-- The same parameter layout works before and after appending data registers. -/
@[expose] def Width (n m : I → ℕ) (args : I → List ℕ) : Prop :=
  ∀ {X : Type} (i : X → I) (tail : X → List ℕ),
    Small (fun x => n (i x)) (fun x => registers (args (i x) ++ tail x)) (fun x => m (i x))

/-- Adding one high bit preserves the word even when it is entirely zero. -/
theorem decode {l : ℕ} (x : Word l) :
    Nat.log 2 (2^l + number x) = l ∧ Place.word l (2^l + number x) = x := by
  have h := Place.number_bound x
  constructor
  · refine Nat.le_antisymm ?_ (Nat.le_log_of_pow_le (by decide) (Nat.le_add_right _ _))
    by_contra! e
    have t : 2^(l+1) ≤ 2^l + number x := Nat.pow_le_of_le_log (by positivity) e
    rw [pow_succ] at t
    omega
  apply Place.inj
  rw [Place.number_word, Nat.add_mod, Nat.mod_self, zero_add]
  simp only [Nat.mod_eq_of_lt h]

/-- The width is available before either input is read. The marked output
is computed on the original registers and uses the original map. -/
theorem complete {req : (i : I) → (Word (n i) × Word (n i) → Word (m i)) → Prop}
    (c : Construct n m args req) (w : Width n m args) :
    Small n (fun i => registers (args i)) m ∧
    ∃ F : (i : I) → Word (n i) × Word (n i) → Word (m i),
      (∀ i, req i (F i)) ∧
      Program (fun z : Calls n => n z.1)
        (fun z => registers (args z.1 ++ [number z.2.1,number z.2.2]))
        (fun z => 2^(m z.1) + number (F z.1 z.2)) := by
  obtain ⟨F,h,p⟩ := c
  have l := w (fun z : Calls n => z.1) (fun z => [number z.2.1,number z.2.2])
  refine ⟨?_,F,h,l.shift.add p⟩
  simpa only [List.append_nil] using w (fun i : I => i) (fun _ => [])

/-- The ordinary and reversed orders use identical input registers.
An optional suffix can carry the moment order. -/
theorem length (p : I → Context) (r : I → ℕ) (suffix : I → List ℕ)
    (b : Mode) (rev : Bool)
    (h : ∀ i, (p i).k₁ ≤ (p i).n ∧ (p i).k₂ ≤ (p i).n ∧
      (p i).u ≤ (p i).n ∧ r i ≤ (p i).n) :
    Width (fun i => (p i).n)
      (fun i => if rev then (Dense.HashJob.mk (p i) (r i)).rev.length b (r i)
                else (p i).length b (r i))
      (fun i => (p i).args ++ [r i] ++ suffix i) := by
  intro X i tail
  let N x := (p (i x)).n
  let v x := registers ((p (i x)).args ++ [r (i x)] ++ suffix (i x) ++ tail x)
  have a := Bounded.self N
  have l : Small N v (fun x => (p (i x)).k₁) :=
    .reg 1 (fun _ => rfl) (a.of_le fun x => (h (i x)).1)
  have t : Small N v (fun x => (p (i x)).k₂) :=
    .reg 2 (fun _ => rfl) (a.of_le fun x => (h (i x)).2.1)
  have u : Small N v (fun x => (p (i x)).u) :=
    .reg 3 (fun _ => rfl) (a.of_le fun x => (h (i x)).2.2.1)
  have d : Small N v (fun x => r (i x)) :=
    .reg 5 (fun _ => rfl) (a.of_le fun x => (h (i x)).2.2.2)
  cases rev <;> cases b
  · exact (l.add t).sub (u.add d)
  · exact l.sub (u.add d)
  · exact (t.add l).sub (u.add d)
  exact t.sub (u.add d)

/-- Both list lengths, with the bit choice fixed before evaluation. -/
theorem reports (p : I → ListCase) (extra : Bool)
    (h : ∀ i, (p i).k ≤ (p i).n ∧ (p i).b ≤ (p i).n ∧
      (p i).t ≤ (p i).n ∧ (p i).obs ≤ (p i).n) :
    Width (fun i => (p i).n) (fun i => (p i).m + extra.toNat) (fun i => (p i).args) := by
  intro X i tail
  let N x := (p (i x)).n
  let v x := registers ((p (i x)).args ++ tail x)
  have a := Bounded.self N
  have k : Small N v (fun x => (p (i x)).k) :=
    .reg 1 (fun _ => rfl) (a.of_le fun x => (h (i x)).1)
  have b : Small N v (fun x => (p (i x)).b) :=
    .reg 2 (fun _ => rfl) (a.of_le fun x => (h (i x)).2.1)
  have t : Small N v (fun x => (p (i x)).t) :=
    .reg 3 (fun _ => rfl) (a.of_le fun x => (h (i x)).2.2.1)
  have u : Small N v (fun x => (p (i x)).obs) :=
    .reg 4 (fun _ => rfl) (a.of_le fun x => (h (i x)).2.2.2)
  exact ((((k.sub u).add (.const 2)).sub ((Small.const 2).mul b)).div
    (t.add (.const 1))).add (.const extra.toNat)

/-- All three dense parameter layouts, including the two disclosure orders. -/
theorem dense (γ : ℝ) {C : ℕ} (hc : 1 ≤ C) (b : Mode) :
    Width (fun i : Density.LengthCases γ C => i.val.n)
      (fun i => i.val.length .sum i.val.r) (fun i => i.val.data) ∧
    Width (fun i : Density.CurveCases γ C => i.val.n)
      (fun i => i.val.length .sum i.val.r) (fun i => i.val.args ++ [i.val.r,i.val.H]) ∧
    Width (fun i : Density.HashCases γ C => i.val.n)
      (fun i => i.val.rev.length b i.val.r) (fun i => i.val.args ++ [i.val.r]) := by
  refine ⟨length (fun i : Density.LengthCases γ C => i.val.toContext)
    (fun i => i.val.r) (fun _ => []) .sum false ?_,?_,?_⟩
  · intro i
    obtain ⟨_,l,t,_,e⟩ := i.property
    have := (Nat.le_mul_of_pos_left _ hc).trans e
    omega
  · refine length (fun i : Density.CurveCases γ C => i.val.toContext)
      (fun i => i.val.r) (fun i => [i.val.H]) .sum false ?_
    intro i
    obtain ⟨_,l,t,_,f,_,e⟩ := i.property
    have c := (Nat.le_mul_of_pos_left _ hc).trans e
    have := Dense.Cells.bounds f
    omega
  refine length (fun i : Density.HashCases γ C => i.val.toContext)
    (fun i => i.val.r) (fun _ => []) b true ?_
  intro i
  obtain ⟨_,l,t,_,e⟩ := i.property
  have z := (Dense.Hashing.charge i.val).trans ((Nat.le_mul_of_pos_left _ hc).trans e)
  unfold Dense.HashJob.B at z
  omega

/-- The rational-change programs need no second entropy register. -/
theorem rational {C : ℕ} (hc : 1 ≤ C) (p : I → ListCase)
    (ok : ∀ i, Expanded.valid C (p i)) (extra : Bool) :
    Width (fun i => (p i).n) (fun i => (p i).m + extra.toNat) (fun i => (p i).args) := by
  refine reports p extra ?_
  intro i
  obtain ⟨_,l,_,_,e⟩ := ok i
  have c := (Nat.le_mul_of_pos_left _ hc).trans e
  let t := (p i).t+1
  let z := scale (p i).n + (p i).b + (p i).obs
  have hz : 1 ≤ z := by unfold z scale; omega
  have d : 1 ≤ Nat.clog 2 (2*t) := Vary.log_pos (Nat.succ_pos _)
  have a : t^2 * Nat.clog 2 (2*t) * z ≤ (p i).k := (Nat.le_add_right _ _).trans c
  have j : t ≤ (p i).k := (Nat.le_self_pow (by decide : 2 ≠ 0) t).trans
    ((Nat.le_mul_of_pos_right _ d).trans ((Nat.le_mul_of_pos_right _ hz).trans a))
  have y : z ≤ (p i).k :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) d)).trans a
  unfold t at j
  unfold z at y
  omega

/-- The full-entropy exceptions are integer tests on the same six registers. -/
theorem longest (p : I → Maximum.Goal) (b : Mode)
    (h : ∀ i, (p i).k₁ ≤ (p i).n ∧ (p i).k₂ ≤ (p i).n ∧
      (p i).u ≤ (p i).n ∧ (p i).r ≤ (p i).n) :
    Width (fun i => (p i).n) (fun i => (p i).optimalBits b (p i).r)
      (fun i => (p i).data) := by
  intro X i tail
  let g x := p (i x)
  let N x := (g x).n
  let v x := registers ((g x).data ++ tail x)
  have a := Bounded.self N
  have s : Small N v N := .reg 0 (fun _ => rfl) a
  have k : Small N v (fun x => (g x).k₁) :=
    .reg 1 (fun _ => rfl) (a.of_le fun x => (h (i x)).1)
  have l : Small N v (fun x => (g x).k₂) :=
    .reg 2 (fun _ => rfl) (a.of_le fun x => (h (i x)).2.1)
  have u : Small N v (fun x => (g x).u) :=
    .reg 3 (fun _ => rfl) (a.of_le fun x => (h (i x)).2.2.1)
  have r : Small N v (fun x => (g x).r) :=
    .reg 5 (fun _ => rfl) (a.of_le fun x => (h (i x)).2.2.2)
  have d : Small N v (fun x => Disclosure.ambient b (N x)) := by
    cases b <;> [exact s.add s; exact s]
  have t : Small N v (fun x => (g x).available b) := by
    cases b <;> [exact k.add l; exact k]
  have q : Program N v (fun x => (g x).lack b) := ((d.sub t).add u).p
  have y : Program N v (fun x => if b = .pair ∨ (g x).k₂ = (g x).n then 2 else 1) := by
    by_cases e : b = .pair
    · simpa [e] using (Program.const (n := N) (v := v) 2)
    simpa [e] using l.p.chooseEQ s.p (.const 2) (.const 1)
  have third := q.chooseEQ (.const 3) (u.p.chooseEQ (.const 0)
    (r.p.chooseEQ (.const 1) (.const 1) (.const 0)) (.const 0)) (.const 0)
  have rest := q.chooseEQ (.const 2) (u.p.chooseEQ (.const 0) (.const 1)
    ((Program.const 3).chooseLE r.p (.const 1) third)) third
  have bonus : Program N v (fun x => (g x).bonus b (g x).r) := by
    refine (q.chooseEQ (.const 1) (u.p.chooseEQ (.const 0)
      (r.p.chooseEQ (.const 2) y (.const 1)) (.const 1)) rest).agree fun x => ?_
    by_cases e : (g x).u = 0 <;> simp [Context.bonus,e,ite_and]
  have w := t.sub (u.add r)
  refine ⟨r.p.chooseEQ (.const 0) (w.p.add (q.chooseLE (.const 1) (.const 1) (.const 0)))
    (q.chooseEQ (.const 0) d.p (w.p.add bonus)), ?_⟩
  refine ((t.b.add d.b).add (.const 2)).of_le fun x => ?_
  have z : (g x).bonus b (g x).r ≤ 2 := by
    simp only [Context.bonus]
    split_ifs <;> decide
  change (g x).optimalBits b (g x).r ≤ (g x).available b + Disclosure.ambient b (g x).n + 2
  simp only [Context.optimalBits,Context.length]
  split_ifs <;> omega

/-- At a cut the last numerical register holds b, with the slack supplied by Views. -/
theorem cut {A C : ℕ}
    (h : ∀ i : Harvest.ViewCases A C, 2*i.val.b+3 ≤ i.val.k₁) :
    Width (fun i : Harvest.ViewCases A C => i.val.n)
      (fun i => i.val.k₁ - (2*i.val.b+2)) (fun i => i.val.args ++ [i.val.b]) := by
  intro X i tail
  let N x := (i x).val.n
  let v x := registers ((i x).val.args ++ [(i x).val.b] ++ tail x)
  have a := Bounded.self N
  have e (x) : (i x).val.k₁ ≤ N x :=
    (Nat.le_add_right _ _).trans (i x).property.2.2.2.2.1
  have l : Small N v (fun x => (i x).val.k₁) := .reg 1 (fun _ => rfl) (a.of_le e)
  have b : Small N v (fun x => (i x).val.b) :=
    .reg 5 (fun _ => rfl) (a.of_le fun x => by have := (h (i x)).trans (e x); omega)
  exact l.sub (((Small.const 2).mul b).add (.const 2))

/-- Recovery takes only four public parameters. -/
theorem copy (b : Mode) :
    Width (fun i : Recovery.Feasible b => i.val.n)
      (fun i => i.val.available b + 1 - i.val.u)
      (fun i => [i.val.n,i.val.k₁,i.val.k₂,i.val.u]) := by
  intro X i tail
  let p x := (i x).val
  let N x := (p x).n
  let v x := registers ([(p x).n,(p x).k₁,(p x).k₂,(p x).u] ++ tail x)
  have a := Bounded.self N
  have e (x) : Recovery.Range (p x) := (i x).property.1
  have l : Small N v (fun x => (p x).k₁) :=
    .reg 1 (fun _ => rfl) (a.of_le fun x => (e x).1)
  have t : Small N v (fun x => (p x).k₂) :=
    .reg 2 (fun _ => rfl) (a.of_le fun x => (e x).2.1)
  have u : Small N v (fun x => (p x).u) :=
    .reg 3 (fun _ => rfl) (a.of_le fun x =>
      (e x).2.2.le.trans ((min_le_left _ _).trans (e x).1))
  have r : Small N v (fun x => (p x).available b) := by
    cases b <;> [exact l.add t; exact l]
  exact (r.add (.const 1)).sub u

/-- Public width calculation and self-delimiting output for the very same maps. -/
theorem widths :
  (∀ {l : ℕ} (x : Word l),
    Nat.log 2 (2^l + number x) = l ∧ Place.word l (2^l + number x) = x) ∧
  (∀ {I : Type} {n m : I → ℕ} {args : I → List ℕ}
    {req : (i : I) → (Word (n i) × Word (n i) → Word (m i)) → Prop},
    Construct n m args req → Paper.evaluable n m args →
    Program n (fun i => registers (args i)) m ∧
    ∃ F : (i : I) → Word (n i) × Word (n i) → Word (m i),
      (∀ i, req i (F i)) ∧
      Program (fun z : Calls n => n z.1)
        (fun z => registers (args z.1 ++ [number z.2.1,number z.2.2]))
        (fun z => 2^(m z.1) + number (F z.1 z.2))) ∧
  (∀ {I : Type} (p : I → Maximum.Goal) (b : Mode),
    (∀ i, (p i).k₁ ≤ (p i).n ∧ (p i).k₂ ≤ (p i).n ∧
      (p i).u ≤ (p i).n ∧ (p i).r ≤ (p i).n) →
    Paper.evaluable (fun i => (p i).n) (fun i => (p i).optimalBits b (p i).r)
      (fun i => (p i).data)) ∧
  ∀ b : Mode, Paper.evaluable (fun i : Recovery.Feasible b => i.val.n)
    (fun i => i.val.available b + 1 - i.val.u)
    (fun i => [i.val.n,i.val.k₁,i.val.k₂,i.val.u]) := by
  refine ⟨@decode,?_,?_,?_⟩
  · intro J n' m' a req h w
    have q : Width n' m' a := by
      intro X i tail
      exact ⟨(w i tail).1,(w i tail).2⟩
    obtain ⟨c,hf⟩ := complete h q
    exact ⟨c.p,hf⟩
  · intro J p b h X i t
    exact ⟨(longest p b h i t).p,(longest p b h i t).b⟩
  · intro b X i t
    exact ⟨(copy b i t).p,(copy b i t).b⟩

/-- In particular the input widths need no decoding convention for a density threshold. -/
theorem dense_widths :
  (∀ (γ : ℝ) {C : ℕ}, 1 ≤ C → ∀ b : Mode,
    Paper.evaluable (fun i : Density.LengthCases γ C => i.val.n)
      (fun i => i.val.length .sum i.val.r) (fun i => i.val.data) ∧
    Paper.evaluable (fun i : Density.CurveCases γ C => i.val.n)
      (fun i => i.val.length .sum i.val.r) (fun i => i.val.args ++ [i.val.r,i.val.H]) ∧
    Paper.evaluable (fun i : Density.HashCases γ C => i.val.n)
      (fun i => i.val.rev.length b i.val.r) (fun i => i.val.args ++ [i.val.r])) ∧
  ∀ {I : Type} {C : ℕ}, 1 ≤ C → ∀ (p : I → ListCase),
    (∀ i, Expanded.valid C (p i)) → ∀ extra : Bool,
    Paper.evaluable (fun i => (p i).n) (fun i => (p i).m + extra.toNat) (fun i => (p i).args) := by
  constructor
  · intro γ C hc b
    obtain ⟨h₁,h₂,h₃⟩ := dense γ hc b
    refine ⟨?_,?_,?_⟩
    · intro X i t
      exact ⟨(h₁ i t).p,(h₁ i t).b⟩
    · intro X i t
      exact ⟨(h₂ i t).p,(h₂ i t).b⟩
    · intro X i t
      exact ⟨(h₃ i t).p,(h₃ i t).b⟩
  · intro J C hc p ok extra X i t
    exact ⟨(rational hc p ok extra i t).p,(rational hc p ok extra i t).b⟩

/-- The cut map has one public width in both applications. -/
theorem cut_widths :
  ∀ {A C : ℕ}, (∀ i : Harvest.ViewCases A C, 2*i.val.b+3 ≤ i.val.k₁) →
    Paper.evaluable (fun i : Harvest.ViewCases A C => i.val.n)
      (fun i => i.val.k₁ - (2*i.val.b+2)) (fun i => i.val.args ++ [i.val.b]) := by
  intro A C h X i t
  exact ⟨(cut h i t).p,(cut h i t).b⟩

end PolylogExtractors.Output
