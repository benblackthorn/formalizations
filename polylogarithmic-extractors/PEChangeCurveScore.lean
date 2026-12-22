module

public import PEProfileEndSeed

public section
noncomputable section

/-! # Evaluating the chosen hash at the first name -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Port

variable {X : Type} {N : X → ℕ} {V : X → ℕ → ℕ} {p : X → Case} {H : Engine} {m : Mode}

theorem rows (h : Port N V p) (C : ℕ) :
    Small N V (fun x => (p x).l - (100*(C+1)*(p x).P*(1+Nat.clog 2 (p x).k)) - (p x).select C) :=
  (h.width.sub (h.length C)).sub (h.select C)

variable (h : Port N V p) (u : ∀ x, H.admits m (p x))
  {z : (x : X) → Word (Disclosure.ambient m (p x).n)}
include h

theorem read {s : (x : X) → Fin (H.ticket m (p x)).D}
    (f : Program N V (fun x => (s x).val)) (j : Program N V (fun x => number (z x))) :
    Program N V (fun x => number ((H.plan m (p x) (u x)).design.H (s x) (z x))) := by
  let t := fun x => (H.ticket m (p x)).send (s x)
  have r : Program N V (fun x => number (t x)) :=
    f.agree fun x => ((H.plan m (p x) (u x)).ok.value (s x)).symm
  have k := (((h.rows H.C).add (h.length H.C)).sub (h.select H.C)).sub h.P
  have y := H.long.call (i := fun x => (H.plan m (p x) (u x)).request)
    (Disclosure.ambient_cost h.dim m) k h.P (z := t) (u := z) r j
  exact y.extract (h.rows H.C) (.const 0)

theorem eval (j : Program N V (fun x => number (z x))) :
    Program N V (fun x => number ((H.plan m (p x) (u x)).design.eval (z x))) := by
  let a := fun x => H.plan m (p x) (u x)
  let s := fun x => (a x).design.parse ((a x).first.G (z x))
  have y : Program N V (fun x => (s x).val) :=
    (h.primary u (z := z) j).mod (h.names u)
  have t := h.read u (z := z) (s := s) y j
  have c := h.secondary u (z := z) j
  have v := t.add ((h.rows H.C).shift.mul c)
  refine (y.add ((h.length H.C).shift.mul v)).agree fun x => ?_
  exact ((a x).ok.packed ((s x,(a x).design.H (s x) (z x)),(a x).second.G (z x))).symm

end PolylogExtractors.ChangeCurve.Port

end

/-! ## Evaluation from the public parameters and the two original words -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

theorem Port.pair {X : Type} {N : X → ℕ} {V : X → ℕ → ℕ} {p : X → Case} {H : Engine} {m : Mode}
    (h : Port N V p) (u : ∀ x, H.admits m (p x))
    {z w : (x : X) → Word (p x).n} (i : Program N V (fun x => number (z x)))
    (j : Program N V (fun x => number (w x))) :
    Program N V (fun x => number (H.run m (p x) (z x,w x))) := by
  have f := Disclosure.first_prog h.dim m (x := z) i
  have g := Disclosure.last_prog h.dim m (x := w) j
  have y := h.eval u (z := fun x =>
    Disclosure.first m (p x).n (z x) + Disclosure.last m (p x).n (w x))
    (Program.binarySum (Disclosure.ambient_cost h.dim m) f g)
  refine y.agree fun x => ?_
  rw [H.equation m (p x) (u x)]
  rfl

theorem Engine.program (H : Engine) : Uniform H.admits H.run := by
  intro m
  let p := fun z : Requests H.admits m => z.1.val
  let N := fun z => (p z).n
  let V := fun z => registers ((p z).args ++ [number z.2.1,number z.2.2])
  let u := Bounded.self N
  have x (z : Requests H.admits m) := Ticket.Ready.small (b := H.ticket m (p z)) z.1.property
  have h : Port N V p :=
    ⟨.reg 0 (fun _ => rfl) u,
     .reg 1 (fun _ => rfl) (u.of_le fun z => (x z).1),
     .reg 2 (fun _ => rfl) (u.of_le fun z => (x z).2.1),
     .reg 3 (fun _ => rfl) (u.of_le fun z => (x z).2.2.1),
     .reg 4 (fun _ => rfl) (u.of_le fun z => (x z).2.2.2.1),
     .reg 5 (fun _ => rfl) (((Bounded.const 3).mul u).of_le fun z => (x z).2.2.2.2)⟩
  have i : Program N V (fun z => number z.2.1) := .reg 6 (fun _ => rfl) (u.word fun z => z.2.1)
  have j : Program N V (fun z => number z.2.2) := .reg 7 (fun _ => rfl) (u.word fun z => z.2.2)
  exact h.pair (H := H) (m := m) (fun z => z.1.property)
    (z := fun z => z.2.1) (w := fun z => z.2.2) i j

end PolylogExtractors.ChangeCurve

end

/-! ## The selected parameter grows and meets the ticket conditions -/

section

open Classical Finset

namespace PolylogExtractors.ChangeCurve.Case
open Ticket
variable {p : Case} {e d C t : ℕ}

theorem select_ready (J C t U : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ B : ℕ, ∀ (p : Case) (mode : Mode), p.Valid → p.t = t → p.ratio = Λ →
      B*p.P^5*p.Q^4*(Nat.clog 2 p.P)^5 ≤ p.k →
        U ≤ p.select C ∧ (Ticket.mk p mode J C (p.select C)).Ready := by
  obtain ⟨V,hV⟩ := budget J C t hΛ
  obtain ⟨B,hB⟩ := fixed_fits C t (U+V)
  refine ⟨B,?_⟩
  intro p mode hp ht he hk
  obtain ⟨hu,h⟩ := hB p hp ht hk
  obtain ⟨hh,hf⟩ := at_pick hu h
  exact ⟨by omega,hV p mode _ hp ht he (by omega) hf⟩

end PolylogExtractors.ChangeCurve.Case

end

/-! ## Reading the joint label through the observation and marked reports -/

section

open Classical

namespace PolylogExtractors.Labels

open Finset

variable {n t l M u : ℕ} {F : Word n × Word n → Word l} {mode : Mode}

/-- Embed the report letters as a list of actual answers. -/
@[expose] def code (t : ℕ) (b : Fin M → Word l) (i : Fin t → Fin M) :
    Fin t → Option (Word l) := fun j => some (b (i j))

theorem coding {b : Fin M → Word l} (hb : Function.Injective b) :
    Function.Injective (code t b) := fun _ _ h =>
  funext fun j => hb (Option.some.inj (congrFun h j))

/-- Keep the observation and decode the report list. Reject lists containing a marker. -/
@[expose] def decode (b : Fin M → Word l)
    (T : Word n → Word u × (Fin t → Fin M) → Word l → ℝ)
    (r : Word n × Word u × (Fin t → Option (Word l))) : Word l → ℝ :=
  if h : ∃ i, code t b i = r.2.2 then T r.1 (r.2.1,h.choose) else fun _ => 0

theorem decoded {b : Fin M → Word l} (hb : Function.Injective b)
    (T : Word n → Word u × (Fin t → Fin M) → Word l → ℝ)
    (y : Word n) (i : Word u × (Fin t → Fin M)) :
    decode b T (y,i.1,code t b i.2) = T y i := by
  have e : ∃ a, code t b a = code t b i.2 := ⟨i.2,rfl⟩
  dsimp only [decode]
  rw [dite_eq_left e, coding hb e.choose_spec]

theorem transfer {a : Fin M → Word n} {v : Word n}
    (h : Function.Injective fun j => F (read mode (a j) v))
    (f : Word n → Word u × (Fin t → Fin M))
    (T : Word n → Word u × (Fin t → Fin M) → Word l → ℝ)
    (hT : ∀ y i z, 0 ≤ T y i z ∧ T y i z ≤ 1)
    (x y : Word n) :
    let b := fun j => F (read mode (a j) v)
    let r := reports mode (fun j x => a ((f x).2 j)) (fun _ _ => v) F x y
    let z := F (read mode x y)
    let D := decode b T (y,(f x).1,r)
    T y (f x) z - avg (T y (f x)) ≤ D z - avg D +
      if ∃ j, read mode (a ((f x).2 j)) v = read mode x y then 1 else 0 := by
  intro b r z D
  by_cases he : ∃ j, read mode (a ((f x).2 j)) v = read mode x y
  · rw [ite_eq_left he]
    have hn : ¬∃ i, code t b i = r := by
      obtain ⟨j,hj⟩ := he
      rintro ⟨i,hi⟩
      have e := congrFun hi j
      simp [code,r,reports,hj] at e
    have e : D = fun _ => 0 := dite_eq_right hn
    rw [e, Avg.czero]
    linarith [(hT y (f x) z).2, Avg.nonneg (fun z => (hT y (f x) z).1)]
  · have e : r = code t b (f x).2 := by
      funext j
      exact ite_eq_right (fun hj => he ⟨j,hj⟩)
    unfold D
    rw [ite_eq_right he, e, decoded h, add_zero]

theorem penalty (x : Word n) (mode : Mode) (a : Fin t → Word n × Word n) :
    avg (fun y => if ∃ j, a j = read mode x y then (1:ℝ) else 0) ≤
      t / (2:ℝ)^n := by
  rw [avg, TV.card_real]
  exact div_le_div_of_nonneg_right (marker mode x a) (by positivity)

end PolylogExtractors.Labels

end

/-! ## The random-label obstruction for either kind of input -/

section

open Classical

namespace PolylogExtractors

namespace Labels

open Finset

variable {n k l : ℕ}

theorem word_support (hk : k ≤ n) : ∃ s : Finset (Word n), s.card = 2^k := by
  have hc : 2^k ≤ (univ : Finset (Word n)).card := by
    rw [card_univ, TV.card]
    exact Nat.pow_le_pow_right (by decide) hk
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq hc
  exact ⟨s,hs⟩

/-- Assign labels from any alphabet of size J. The mean μ counts points per
    label and letter, using the largest column image for every column. -/
theorem column_assignment (mode : Mode) (F : Word n × Word n → Word l)
    (I : Type) [Fintype I] {s : Finset (Word n)} {J μ : ℝ}
    (hj : (Fintype.card I:ℝ) = J) (hJ : 0 < J) (hμ : 0 < μ)
    (hs : (s.card:ℝ) = μ * (letters mode F) * J) :
    let G := fun y x => F (read mode x y)
    ∃ f : Word n → I,
      s.card * (excess (letters mode F / (2:ℝ)^l) μ - 1/J/2 - Real.sqrt (J/s.card)/2) ≤
        avg (fun y => ∑ x ∈ s, (test s (G y) f (f x) (G y x) - avg (test s (G y) f (f x)))) := by
  intro G
  obtain ⟨hM,hL⟩ := size mode F
  have : Nonempty I := Fintype.card_pos_iff.mp (by
    rw [← hj] at hJ
    exact_mod_cast hJ)
  have hpos : 0 < s.card := by
    have hp : (0:ℝ) < s.card := by rw [hs]; positivity
    exact_mod_cast hp
  have hm : (letters mode F:ℝ) * μ = s.card * chance I := by
    rw [chance, hj, hs]
    field_simp
  have eqn : letters mode F / (2:ℝ)^l * μ = s.card * chance I / Fintype.card (Word l) := by
    rw [← hm, TV.card_real]
    ring
  have him : ∀ y, (@image _ _ (fun a b => propDecidable (a=b)) (G y) s).card ≤
      letters mode F := by
    rw [Subsingleton.elim (fun a b : Word l => propDecidable (a=b))
      (inferInstance : DecidableEq (Word l))]
    exact small mode F s
  obtain ⟨f,hf⟩ := assignment I G him hL hμ hpos hm eqn
  rw [chance,hj] at hf
  exact ⟨f,hf⟩

end Labels

namespace Expanded

open Finset

/-- A `k`-source, `u` bits of left leakage, `t` left changes and one fixed right replacement
witness `rowError ≥ bound`. -/
@[expose] def rowAttack {n l : ℕ} (mode : Mode) (F : Word n × Word n → Word l)
    (k t u : ℕ) (bound : ℝ) : Prop :=
  ∃ p, Source p k ∧ ∃ (a : Word n → Word u) (f : Changes n t) (y₀ : Word n),
      bound ≤ rowError mode F p a f y₀

/-- The labels combine u observed bits with t letters from a maximum image. -/
@[expose] def RandomRows : Prop :=
  ∀ (mode : Mode) (n k t l u : ℕ), 0 < n → k ≤ n → 1 ≤ t →
    ∀ F : Word n × Word n → Word l,
      let K := (2:ℝ)^k
      let M := (letters mode F : ℝ)
      let J := (2:ℝ)^u * M^t
      let θ := M / (2:ℝ)^l
      let μ := K / (M*J)
      rowAttack mode F k t u
        (excess θ μ - 1/J - Real.sqrt (J/K)/2 - t*(2/(2:ℝ)^n))

open Labels
variable {n k t l u : ℕ} {F : Word n × Word n → Word l} {mode : Mode}

/-- The maximum in changeError includes the error with a uniform disclosed column. -/
theorem rowAttack.toLabel {r : ℝ} (hk : k ≤ n) (h : rowAttack mode F k t u r) :
    labelAttack mode F k t u r := by
  obtain ⟨p,hp,a,f,y₀,e⟩ := h
  have hc : 2^k ≤ (univ : Finset (Word n)).card := by
    rw [card_univ,TV.card]
    exact Nat.pow_le_pow_right (by decide) hk
  refine ⟨p,PolylogExtractors.flat univ,hp,from_flat hc,a,Urn.row_rank,f,y₀,?_⟩
  unfold changeError
  exact e.trans (le_max_right _ _)

/-- Observe the first component and realize the letters in a single column.
    A marker makes the test zero under both laws, costing one collision probability. -/
theorem report_score
    (f : Word n → Word u × (Fin t → Fin (letters mode F)))
    (T : Word n → Word u × (Fin t → Fin (letters mode F)) → Word l → ℝ)
    (hT : ∀ y i z, 0 ≤ T y i z ∧ T y i z ≤ 1)
    {s : Finset (Word n)} (hs : s.card = 2^k) {r : ℝ}
    (hr : s.card * r ≤ avg (fun y => ∑ x ∈ s,
      (T y (f x) (F (read mode x y)) - avg (T y (f x))))) :
    rowAttack mode F k t u (r - t / (2:ℝ)^n) := by
  obtain ⟨v,a,h⟩ := realize mode F
  let b := fun j => F (read mode (a j) v)
  let A := fun x (_ : Word n) => (f x).1
  let g : Changes n t := fun j x => a ((f x).2 j)
  let w := fun (_ : Fin t) (_ : Word n) => v
  let out : Word n → Word n → Word l := fun x y => F (read mode x y)
  let keep := fun x y => (y,A x y,reports mode g w F x y)
  let D := decode b T
  refine ⟨PolylogExtractors.flat s,from_flat hs.ge,fun x => (f x).1,g,v,?_⟩
  have hD : ∀ y z, 0 ≤ D y z ∧ D y z ≤ 1 := by
    intro y z
    unfold D decode
    split
    · exact hT _ _ _
    · simp
  refine le_trans ?_ (TV.bounded (keep := keep) (out := out) (p := PolylogExtractors.flat s)
    (q := PolylogExtractors.flat univ) (w := fun _ _ => 1) (T := D) hD)
  have hp : 0 < s.card := by rw [hs]; positivity
  rw [TV.score, flat_pair, le_div_iff₀ (by positivity)]
  let E (x y : Word n) : ℝ :=
    if ∃ j, read mode (g j x) v = read mode x y then 1 else 0
  have e : avg (fun y => ∑ x ∈ s, E x y) ≤ s.card * ((t:ℝ) / 2^n) := by
    rw [Avg.sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x _ => penalty x mode fun j => read mode (g j x) v
  have hs' := hr.trans (Avg.mono fun y => sum_le_sum fun x _ => transfer h f T hT x y)
  simp only [sum_add_distrib, Avg.add] at hs'
  change s.card * r ≤ avg (fun y => ∑ x ∈ s,
    (D (keep x y) (out x y) - avg (D (keep x y)))) + avg (fun y => ∑ x ∈ s, E x y) at hs'
  linarith only [e,hs']

theorem random_rows : RandomRows := by
  intro mode n k t l u _ hk _ F K M J θ μ
  obtain ⟨s,hs⟩ := Labels.word_support hk
  have hM : 0 < M := by unfold M; exact_mod_cast (Labels.size mode F).1
  have hJ : 0 < J := by unfold J; positivity
  have hμ : 0 < μ := by unfold μ K; positivity
  let I := Word u × (Fin t → Fin (letters mode F))
  have hj : (Fintype.card I:ℝ) = J := by
    rw [Fintype.card_prod, TV.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    simp [J,M]
  have e : (s.card:ℝ) = K := by rw [hs]; simp [K]
  have mean : (s.card:ℝ) = μ * M * J := by
    unfold μ
    rw [e, mul_assoc, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨f,hf⟩ := Labels.column_assignment mode F I hj hJ hμ mean
  let G := fun y x => F (read mode x y)
  have score := report_score (mode := mode) (F := F) f (fun y => Labels.test s (G y) f)
    (fun y => Labels.test_bounds s (G y) f) hs hf
  rw [e] at score
  obtain ⟨p,hp,a,g,v,h⟩ := score
  refine ⟨p,hp,a,g,v,le_trans ?_ h⟩
  have hj' : 0 ≤ 1 / J := by positivity
  have ht : 0 ≤ (t:ℝ) / (2:ℝ)^n := by positivity
  rw [show (t:ℝ)*(2/2^n) = 2*(t/2^n) by ring]
  linarith only [hj',ht]

end Expanded

/-- Randomize the observation and report letters together in a maximum image. -/
theorem Proofs.labels : RandomLabels := by
  intro mode n k t l u hn hk ht F
  exact Expanded.rowAttack.toLabel hk (Expanded.random_rows mode n k t l u hn hk ht F)

end PolylogExtractors

end

/-! ## Combining label tests with disjoint numbering -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

variable {n k t l j u J H M C : ℕ} {α β θ μ Λ z w K r R : ℝ}
  {mode : Mode} {F : Word n × Word n → Word l} {s p : Finset (Word n)}

/-- Number the labels in an initial interval. Only the selected points need labels. -/
@[expose] def Score (mode : Mode) (F : Word n × Word n → Word l) (s : Finset (Word n))
    (j : ℕ) (r : ℝ) : Prop :=
  ∃ (f : Word n → ℕ) (T : Word n → ℕ → Word l → ℝ),
    (∀ x ∈ s, f x < j) ∧ (∀ y i z, 0 ≤ T y i z ∧ T y i z ≤ 1) ∧
    r ≤ avg (fun y => ∑ x ∈ s, (T y (f x) (F (read mode x y)) - avg (T y (f x))))

theorem Score.weaken (h : Score mode F s j r) (a : j ≤ J) (b : R ≤ r) :
    Score mode F s J R := by
  obtain ⟨f,T,c,t,g⟩ := h
  exact ⟨f,T,fun x e => (c x e).trans_le a,t,b.trans g⟩

theorem Score.zero (e : s.card = 0) : Score mode F s j 0 := by
  rw [card_eq_zero.mp e]
  exact ⟨fun _ => 0,fun _ _ _ => 0,by simp,by simp,by simp [Avg.czero]⟩

theorem Score.join (h : Score mode F p j r) (g : Score mode F (s \ p) J R) (b : p ⊆ s) :
    Score mode F s (j+J) (r+R) := by
  obtain ⟨f,T,c,t,a⟩ := h
  obtain ⟨u,V,d,v,l⟩ := g
  let L := fun x => if x ∈ p then f x else j+u x
  let U := fun y i => if i < j then T y i else V y (i-j)
  refine ⟨L,U,?_,?_,?_⟩
  · intro x e
    by_cases k : x ∈ p
    · rw [show L x = f x from ite_eq_left k]
      exact (c x k).trans_le (Nat.le_add_right _ _)
    rw [show L x = _ from ite_eq_right k]
    exact Nat.add_lt_add_left (d x (mem_sdiff.mpr ⟨e,k⟩)) j
  · intro y i z
    unfold U
    split
    · exact t _ _ _
    exact v _ _ _
  apply (add_le_add a l).trans
  rw [← Avg.add]
  refine Avg.mono fun y => le_of_eq ?_
  rw [add_comm,← sum_sdiff b]
  congr 1
  · apply sum_congr rfl
    intro x e
    simp [U,L,(mem_sdiff.mp e).2]
  apply sum_congr rfl
  intro x e
  simp only [U,L,ite_eq_left e,ite_eq_left (c x e)]

end PolylogExtractors.ChangeCurve

end
