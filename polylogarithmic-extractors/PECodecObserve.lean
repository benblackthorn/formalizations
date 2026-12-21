module

public import PECodecRequest

public section
noncomputable section

/-! # What a prefix of the simulated execution retains -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Code
variable {n m t c h : ℕ} {δ : ℝ} {D : Decoder n m} {E : Encoder n m t}
    {T : Type} [Fintype T] {H : Word n → Word n → T}

variable {ℓ j : ℕ} {L : Table n (WordPair ℓ)} {f : Request n m ℓ}
    {d : Bool}

abbrev Replies (m j : ℕ) := Fin j → Report m
@[expose] def collected (D : Decoder n m) (f : Request n m ℓ)
    (L : Table n (WordPair ℓ)) (j : ℕ) : Table n (Replies m j) :=
  fun x y => history D f (L x y) (x,y) j

@[expose] def spent (d : Bool) (ℓ m h j : ℕ) :=
  ℓ + (if d then j-1 else 0)*(m+1) + j*(13*h)

@[expose] def sent (d : Bool) (ℓ m h j : ℕ) :=
  ℓ + (if d then j else 0)*(m+1) + j*(13*h)

@[expose] def price (d : Bool) (ℓ m h j : ℕ) :=
  ℓ + (if d then j-1 else j/2)*(m+1) + j*(13*h)

/-- With feedback all but the most recent report are public. -/
@[expose] def prior (H : Table n T) (R : Table n (Replies m j)) :=
  ∀ i : Fin j, 0 < i.val → ∃ u : T → Report m, ∀ x y, u (H x y) = R x y i

@[expose] def chain (E : Encoder n m t) (D : Decoder n m) (L : Table n (WordPair ℓ))
    (f : Request n m ℓ) (d : Bool) (h j : ℕ) (δ : ℝ) :=
  ∃ (T : Type) (_ : Fintype T) (H : Table n T) (root : T → WordPair ℓ)
    (R : Table n (Replies m j)) (P : Table n ℝ),
    Budget H (spent d ℓ m h j) (spent d ℓ m h j) ∧ (∀ x y, root (H x y) = L x y) ∧
    (∀ i, Held H (fun x y => R x y i)) ∧ (d = true → prior H R) ∧
    agrees (collected D f L j) R P ∧ Toll E P (j*(3*δ))

theorem start (l : Budget L ℓ ℓ) : chain E D L f d h 0 δ := by
  let F : Table n (Replies m 0) := fun _ _ => Fin.elim0
  have g : spent d ℓ m h 0 = ℓ := by simp [spent]
  refine ⟨_,inferInstance,L,id,F,fun _ _ => 0,by rw [g]; exact l,fun _ _ => rfl,
    fun i => Fin.elim0 i,fun _ i => Fin.elim0 i,?_,?_⟩
  · exact fun _ _ => ⟨le_rfl,fun e => False.elim (e (Subsingleton.elim _ _))⟩
  intro z
  simp [sample,ambient,Avg.czero]

theorem advance : spent d ℓ m h (j+1) = sent d ℓ m h j + 13*h := by
  simp only [spent,sent,Nat.add_sub_cancel,Nat.succ_mul,Nat.add_assoc]

theorem order : price d ℓ m h j ≤ price d ℓ m h (j+1) := by
  unfold price
  apply Nat.add_le_add
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by split <;> omega)) _
  exact Nat.mul_le_mul_right _ (by omega)

theorem covered : spent d ℓ m h j ≤ price d ℓ m h j := by
  unfold spent price
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (by split <;> omega)) _) _

end Code

end PolylogExtractors.SplitState

end

/-! ## Only feedback discloses earlier modified reports -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Code
variable {n m t c h : ℕ} {δ : ℝ} {D : Decoder n m} {E : Encoder n m t}
    {T : Type} [Fintype T] {H : Word n → Word n → T}

variable {ℓ j : ℕ} {L : Table n (WordPair ℓ)} {f : Request n m ℓ}
    {d : Bool}

omit [Fintype T] in
theorem prior.tail {R : Table n (Replies m (j+1))} (a : prior H R) :
    ∃ v : T → Replies m j, ∀ x y i, v (H x y) i = R x y i.succ := by
  choose u b using fun i : Fin j => a i.succ (Nat.succ_pos _)
  exact ⟨fun t i => u i t,fun x y i => b _ _ _⟩

theorem prepare {R : Table n (Replies m j)} (s : Budget H (spent d ℓ m h j) (spent d ℓ m h j))
    (each : ∀ i, Held H (fun x y => R x y i)) (a : d = true → prior H R) (hm : 1 ≤ m) :
    ∃ (I : Type) (_ : Fintype I) (J : Table n I) (old : I → T) (v : I → Replies m j),
      Budget J (sent d ℓ m h j) (sent d ℓ m h j) ∧ (∀ x y, old (J x y) = H x y) ∧
      (d = true → ∀ x y, v (J x y) = R x y) := by
  cases d with
  | false => exact ⟨T,inferInstance,H,id,fun _ _ => none,s,fun _ _ => rfl,by simp⟩
  | true =>
    cases j with
    | zero => exact ⟨T,inferInstance,H,id,fun _ => Fin.elim0,s,fun _ _ => rfl,
        fun _ _ _ => Subsingleton.elim _ _⟩
    | succ j =>
      have e : spent true ℓ m h (j+1)+(m+1) = sent true ℓ m h (j+1) := by
        simp only [spent,sent,↓reduceIte,Nat.add_sub_cancel,Nat.succ_mul]
        omega
      obtain ⟨u,b⟩ := (a rfl).tail
      refine ⟨T × Report m,inferInstance,fun x y => (H x y,R x y 0),Prod.fst,
        fun t => Fin.cons t.2 (u t.1),?_,fun _ _ => rfl,?_⟩
      · rw [← e]
        exact (each 0).announce s (Held.report_card hm)
      intro _ x y
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · exact Fin.cons_zero _ _
      exact (Fin.cons_succ _ _ _).trans (b _ _ _)

end Code

end PolylogExtractors.SplitState

end

/-! ## A new request, up to the first discrepancy of the two histories -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Code
variable {n m t c h : ℕ} {δ : ℝ} {D : Decoder n m} {E : Encoder n m t}
    {T : Type} [Fintype T] {H : Word n → Word n → T}

variable {ℓ j : ℕ} {L : Table n (WordPair ℓ)} {f : Request n m ℓ}
    {d : Bool}

variable {R : Table n (Replies m j)} {M : Table n (Report m)}

@[expose] def prepend (M : Table n (Report m)) (R : Table n (Replies m j)) :
    Table n (Replies m (j+1)) := fun x y => Fin.cons (M x y) (R x y)

omit [Fintype T] in
theorem prepend_law (a : Held H M) (b : ∀ i, Held H (fun x y => R x y i)) :
    ∀ i, Held H (fun x y => prepend M R x y i) := by
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa only [prepend,Fin.cons_zero] using a
  simpa only [prepend,Fin.cons_succ] using b k

omit [Fintype T] in
theorem new_prior {u : T → Replies m j} (e : ∀ x y, u (H x y) = R x y) :
    prior H (prepend M R) := by
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · intro h
    exact False.elim ((Nat.lt_irrefl _) h)
  intro _
  refine ⟨fun t => u t k,?_⟩
  intro x y
  simp only [prepend,e,Fin.cons_succ]

omit [Fintype T] in
theorem current {u : T → Replies m j} {q : T → WordPair ℓ} (b : Permitted d f)
    (l : ∀ x y, q (H x y) = L x y) (e : d = true → ∀ x y, u (H x y) = R x y)
    {x y : Word n} (a : collected D f L j x y = R x y)
    (g : read D H (fun t => f (q t) j (u t)) x y = M x y) :
    collected D f L (j+1) x y = prepend M R x y := by
  have t : f (L x y) j (u (H x y)) = f (L x y) j (R x y) := by
    rcases b with b|b
    · rw [e b]
    exact b _ _ _ _
  rw [read,l,t] at g
  rw [collected,history,prepend]
  unfold collected at a
  simp only [a,g]

end Code

end PolylogExtractors.SplitState

end

/-! ## The simulated run for both forms of access -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Code
variable {n m t c h : ℕ} {δ : ℝ} {D : Decoder n m} {E : Encoder n m t}
    {T : Type} [Fintype T] {H : Word n → Word n → T}

variable {ℓ j : ℕ} {L : Table n (WordPair ℓ)} {f : Request n m ℓ}
    {d : Bool}

theorem build (s : Screen E D c δ) (q : Simulate D c h δ) (hm : 1 ≤ m)
    (l : Budget L ℓ ℓ) (b : Permitted d f) (e : price d ℓ m h j ≤ c) :
    chain E D L f d h j δ := by
  induction j with
  | zero => exact start l
  | succ j ih =>
    obtain ⟨T,k,H,root,R,P,U,u,x,y,a,g⟩ := ih (order.trans e)
    obtain ⟨I,i,J,old,w,V,v,y'⟩ := prepare U x y hm
    have r : ∀ x y, (root ∘ old) (J x y) = L x y := fun x y => by simp [v,u]
    have d₀ : sent d ℓ m h j + 13*h ≤ c := by rw [← advance]; exact covered.trans e
    let A := fun i => f ((root ∘ old) i) j (w i)
    obtain ⟨N,t,K,prev,M,Q,W,g₁,m₁,m₂,m₃⟩ := extension s q V d₀ A
    have z : ∀ x y, (old ∘ prev) (K x y) = H x y := fun x y => by simp [g₁,v]
    refine ⟨N,t,K,(root ∘ old) ∘ prev,prepend M R,fun x y => P x y + Q x y,
      ?_,?_,prepend_law m₁ (fun i => (x i).later z),?_,?_,?_⟩
    · rw [advance]
      exact W
    · exact fun x y => (congrArg (root ∘ old) (g₁ x y)).trans (r _ _)
    · intro h
      exact new_prior (u := w ∘ prev)
        fun x y => (congrArg w (g₁ x y)).trans (y' h x y)
    · exact a.more m₂ fun _ _ => current b r y'
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact g.add m₃

end Code

end PolylogExtractors.SplitState

end

/-! ## Recovering the simulated list from one selected state -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Code
variable {n m t c h : ℕ} {δ : ℝ} {D : Decoder n m} {E : Encoder n m t}
    {T : Type} [Fintype T] {H : Word n → Word n → T}

variable {ℓ j : ℕ} {L : Table n (WordPair ℓ)} {f : Request n m ℓ}
    {d : Bool}

omit [Fintype T] in
theorem last {R : Table n (Replies m j)}
    (each : ∀ i, Held H (fun x y => R x y i)) (a : prior H R) : Held H R := by
  cases j with
  | zero => exact fun _ => Or.inl ⟨fun _ => Fin.elim0,fun _ _ _ => Subsingleton.elim _ _⟩
  | succ j =>
    obtain ⟨u,e⟩ := a.tail
    have b := (each 0).post (fun t z => (Fin.cons z (u t) : Replies m (j+1)))
    have eq : (fun x y => (Fin.cons (R x y 0) (u (H x y)) : Replies m (j+1))) = R := by
      funext x y i
      refine Fin.cases ?_ (fun k => ?_) i
      · exact Fin.cons_zero _ _
      exact (Fin.cons_succ _ _ _).trans (e _ _ _)
    exact eq ▸ b

theorem recover (a : chain E D L f d h j δ) (hm : 1 ≤ m) :
    ∃ (I : Type) (_ : Fintype I) (J : Table n I) (old : I → WordPair ℓ)
      (R : Table n (Replies m j)) (P : Table n ℝ),
      Budget J (price d ℓ m h j) (price d ℓ m h j) ∧ (∀ x y, old (J x y) = L x y) ∧
      Held J R ∧ agrees (collected D f L j) R P ∧ Toll E P (j*(3*δ)) := by
  obtain ⟨T,k,H,o,R,P,U,u,x,y,e,g⟩ := a
  cases d with
  | true =>
    exact ⟨T,k,H,o,R,P,U,u,last x (y rfl),e,g⟩
  | false =>
    have w : spent false ℓ m h j + j/2*(m+1) = price false ℓ m h j := by
      simp [spent,price]
      omega
    obtain ⟨J,b,r,a⟩ := Gather.share x U (Held.report_card hm)
    rw [w] at b
    exact ⟨_,inferInstance,J,o ∘ Prod.fst,R,P,b,
      fun i j => (congrArg o (r i j)).trans (u _ _),a,e,g⟩

end Code

end PolylogExtractors.SplitState

end

/-! ## Comparing every event on the list of reports -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Code
variable {n m t c h : ℕ} {δ : ℝ} {D : Decoder n m} {E : Encoder n m t}
    {T : Type} [Fintype T] {H : Word n → Word n → T}

@[expose] def Binary (U : T → ℝ) := ∀ t, U t = 0 ∨ U t = 1

omit [Fintype T] in
theorem Binary.unit {U : T → ℝ} (u : Binary U) : unitTest U := by
  intro t
  rcases u t with e|e <;> rw [e] <;> norm_num

theorem distribution {p q : T → ℝ} (a : ∑ t, p t = 1) (b : ∑ t, q t = 1)
    (e : ∀ U : T → ℝ, Binary U → (∑ t, p t * U t) - (∑ t, q t * U t) ≤ δ) :
    tv p q ≤ δ := by
  let U (t : T) : ℝ := if q t ≤ p t then 1 else 0
  have h : Binary U := by
    intro t
    unfold U
    split <;> simp
  apply tv_le a b
  intro V w
  refine le_trans ?_ (e U h)
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [← sub_mul,← sub_mul]
  unfold U
  split
  · next v => exact mul_le_mul_of_nonneg_left (w t).2 (sub_nonneg.mpr v)
  next v => exact mul_le_mul_of_nonpos_left (w t).1 (sub_nonpos.mpr (le_of_not_ge v))

theorem events {R : WordPair n → T} (z : Word m)
    (e : ∀ U : T → ℝ, Binary U →
      let F := fun x y => U (R (x,y))
      sample E z F - ambient F ≤ δ) :
    tv (marginalLaw (marginalLaw (fair t) (E z)) R)
       (marginalLaw (independent n) R) ≤ δ := by
  rw [Machine.marginal_again]
  have a : ∑ x, fair t x = 1 := by
    simpa only [mul_one] using (show ∑ x, fair t x * 1 = 1 by rw [Bit.fair_avg,Avg.const])
  have b : ∑ x, independent n x = 1 := by
    simpa only [mul_one,ambient,Avg.const] using ambient_sum (n := n) (fun _ _ => 1)
  refine distribution ((Net.marg_sum _ _).trans a) ((Net.marg_sum _ _).trans b) ?_
  intro U h
  rw [← Compression.moved,← Compression.moved,Bit.fair_avg]
  have g := ambient_sum (n := n) (fun x y => U (R (x,y)))
  simp only [Prod.mk.eta] at g
  rw [g]
  exact e U h

end Code

end PolylogExtractors.SplitState

end

/-! ## One bit for a specified event on one retained state -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Code
variable {n m t c h : ℕ} {δ : ℝ} {D : Decoder n m} {E : Encoder n m t}
    {T : Type} [Fintype T] {H : Word n → Word n → T}

theorem Screen.bit (s : Screen E D c δ) {r : ℕ} (L : Budget H r r) (w : r+1 ≤ c)
    {F : Table n Bool} (a : Held H F) (z : Word m) :
    let G := fun x y => if F x y then (1:ℝ) else 0
    sample E z G - ambient G ≤ δ := by
  have b := a.announce L (show Fintype.card Bool ≤ 2^1 by simp)
  let U := fun i : T × Bool => fun _ : Report m => if i.2 then (1:ℝ) else 0
  have e : ∀ i, unitTest (U i) := by
    intro i j
    unfold U
    split <;> norm_num
  exact s (b.relax w w) (fun _ => (id,id)) U e z

theorem Screen.held (s : Screen E D c δ) {r : ℕ} (L : Budget H r r) (w : r+1 ≤ c)
    {Y Z : Type} {F : Table n Y} (a : Held H F) (u : T → Y → Z) (G : Z → ℝ)
    (b : Binary G) (z : Word m) :
    let W := fun x y => G (u (H x y) (F x y))
    sample E z W - ambient W ≤ δ := by
  let test := fun t a => decide (G (u t a) = 1)
  have h := s.bit L w (a.post test) z
  simp only [test,decide_eq_true_eq] at h
  have e (v : Z) : (if G v = 1 then (1:ℝ) else 0) = G v := by
    rcases b v with r|r <;> simp [r]
  simpa only [e] using h

theorem transfer {F G P : Table n ℝ} (x : ∀ i j, |F i j - G i j| ≤ P i j) (z : Word m) :
    sample E z F - ambient F ≤
      (sample E z G - ambient G) + (sample E z P + ambient P) := by
  have a : sample E z F - sample E z G ≤ sample E z P := by
    rw [sample,sample,← Avg.sub]
    exact Avg.mono fun i => (abs_sub_le_iff.mp (x _ _)).1
  have b : ambient G - ambient F ≤ ambient P := by
    rw [ambient,ambient,← Avg.sub]
    refine Avg.mono fun i => ?_
    rw [← Avg.sub]
    exact Avg.mono fun j => (abs_sub_le_iff.mp (x _ _)).2
  linarith only [a,b]

end Code

end PolylogExtractors.SplitState

end
