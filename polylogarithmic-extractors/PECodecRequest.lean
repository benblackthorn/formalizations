module

public import PETalk

public section
noncomputable section

/-! # Local recovery and the failure flag after projection -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

theorem Held.pull {X Y X' Y' T M : Type} {H : X → Y → T} {F : X → Y → M}
    (d : Held H F) (f : X' → X) (g : Y' → Y) :
    Held (fun x y => H (f x) (g y)) (fun x y => F (f x) (g y)) := by
  intro t
  rcases d t with ⟨u,a⟩|⟨u,a⟩
  · exact .inl ⟨u ∘ f,fun _ _ => a _ _⟩
  exact .inr ⟨u ∘ g,fun _ _ => a _ _⟩

namespace Layout
open Code
variable {p : Format} {n m f t c h v : ℕ} {B : Machine p}
    (l : Layout p n m f t) {T : Type} [Fintype T] (H : Table n T) (a : T → LocalMaps n)

open Machine.Relay

omit [Fintype T] in
theorem failure (w : B.Split) (h : ℕ) (x y : p.State) :
    protest (force (final w (l.translated H) (l.first a) (l.second a) h x y))
      (Code.read (l.decode B) H a (l.state.symm x) (l.state.symm y)) ≤
        missed w (l.translated H) (l.first a) (l.second a) h x y := by
  rw [← response_eq,protest]
  split
  · next e =>
    have u : trueReport B (l.translated H) (l.first a) (l.second a) x y ≠ some none :=
      fun r => e.2 (congrArg l.lower r)
    rw [missed,ite_eq_left ⟨e.1,u⟩]
  exact good _ _ _ _ _

omit [Fintype T] in
theorem deliver (w : B.Split) (h : ℕ) :
    let J := fun i j => final w (l.translated H) (l.first a) (l.second a) h (l.state i) (l.state j)
    Held J (fun i j => Code.rewrite (force (J i j)) (Code.read (l.decode B) H a i j)) := by
  have u := (holder w (l.translated H) (l.first a) (l.second a) h).pull l.state l.state
  refine Eq.mp (congrArg (Held _) ?_) (u.post (fun _ => l.lower))
  funext i j
  dsimp
  rw [l.original_eq H a B,Code.rewrite,fast]
  split <;> rfl

end Layout

end PolylogExtractors.SplitState

end

/-! ## Simulating a fresh request with the original states -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Layout
open Code
variable {p : Format} {n m f t c h v : ℕ} {B : Machine p}
    (l : Layout p n m f t) {T : Type} [Fintype T] (H : Table n T) (a : T → LocalMaps n)

open Machine.Relay

theorem simulation (w : B.Split) (e : B.Primed h v c) :
    Simulate (l.decode B) c h (100*(1/(2:ℝ)^v)) := by
  intro T _ H r L hr a
  let J := final w (l.translated H) (l.first a) (l.second a) h
  have g : Budget (l.translated H) r r := L.pull l.state.symm l.state.symm
  refine ⟨Final T p,inferInstance,fun x y => J (l.state x) (l.state y),
    fun t => t.1.1.1.1.1,force,(cost_final w (l.first a) (l.second a) e g).pull l.state l.state,
    ?_,l.deliver H a w h,?_⟩
  · intro x y
    change H (l.state.symm (l.state x)) (l.state.symm (l.state y)) = H x y
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rw [l.ambient_eq]
  have u := Mean.dice_source p.State
  refine (Mean.mono u u ?_).trans (independent_error w (l.first a) (l.second a) e g hr)
  intro x y
  simp only [Equiv.apply_symm_apply]
  exact l.failure H a w h x y

end Layout

theorem Spec.simulate {A : ℕ} {kit : JointCells.Kit A} {p : Params}
    (w : Room A (Spec.cost kit) p) (ha : 1 ≤ A) :
    Code.Simulate (Spec.decoder w ha) p.ℓ (Spec.h p) (100*(1/(2:ℝ)^Spec.v p)) :=
  (Spec.layouts w).simulation (Spec.parts w ha) (Spec.primed w ha)

end PolylogExtractors.SplitState

end

/-! ## Announcing a held value and retaining earlier transcript data -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Held
variable {X Y T I U : Type} [Fintype X] [Fintype Y] {a b r : ℕ}
  {H : X → Y → T} {J : X → Y → I} {F : X → Y → U}

omit [Fintype X] [Fintype Y] in
theorem later (h : Held H F) {old : I → T} (u : ∀ x y, old (J x y) = H x y) :
    Held J F := by
  intro i
  rcases h (old i) with ⟨f,e⟩|⟨f,e⟩
  · exact Or.inl ⟨f,fun x y w => e _ _ ((u x y).symm.trans (congrArg _ w))⟩
  exact Or.inr ⟨f,fun x y w => e _ _ ((u x y).symm.trans (congrArg _ w))⟩

theorem announce [Fintype U] (h : Held H F) (l : Budget H a b)
    (e : Fintype.card U ≤ 2^r) :
    Budget (fun x y => (H x y,F x y)) (a+r) (b+r) := by
  have t (i : T) : ∃ g : X → Y → U, Budget g r r ∧ ∀ x y, H x y = i → g x y = F x y := by
    rcases h i with ⟨f,d⟩|⟨f,d⟩
    · exact ⟨fun x _ => f x,(Budget.left (Budget.labels f e)).relax le_rfl (Nat.zero_le _),
        fun _ _ w => (d _ _ w).symm⟩
    exact ⟨fun _ y => f y,(Budget.right (Budget.labels f e)).relax (Nat.zero_le _) le_rfl,
      fun _ _ w => (d _ _ w).symm⟩
  choose g G d using t
  have eq : (fun x y => (H x y,g (H x y) x y)) = (fun x y => (H x y,F x y)) :=
    funext fun x => funext fun y => Prod.ext rfl (d _ _ _ rfl)
  exact eq ▸ l.thenRead G

theorem report_card {m : ℕ} (e : 1 ≤ m) : Fintype.card (Report m) ≤ 2^(m+1) := by
  have h : 2 ≤ (2:ℕ)^m := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) e
  unfold Report
  rw [Fintype.card_option,Fintype.card_option,TV.card,pow_succ]
  omega

end Held

end PolylogExtractors.SplitState

end

/-! ## Sending the reports held by one selected group -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Gather
variable {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U] [Nonempty U] {q k : ℕ}

/-- Ordered list of k local values to gather at one transcript leaf. -/
abbrev Bundle (k : ℕ) (U : Type) := Fin k → U

theorem send (S : Finset (Fin k)) (a : S.card ≤ k/2)
    (u : Fintype.card U ≤ 2^q)
    (D : X → Y → Prop) (F : X → Y → Bundle k U)
    (left : ∀ i ∈ S, ∃ f : X → U, ∀ x y, D x y → F x y i = f x)
    (right : ∀ i ∉ S, ∃ g : Y → U, ∀ x y, D x y → F x y i = g y) :
    ∃ J : X → Y → Bundle k U, Budget J (k/2*q) (k/2*q) ∧
      ∀ w, ∃ v : Y → Bundle k U, ∀ x y, D x y → J x y = w → F x y = v y := by
  let d := Classical.arbitrary U
  choose f ef using (fun i : S => left i.val i.property)
  choose g eg using (fun i : {i // i ∉ S} => right i.val i.property)
  let G (x : X) := fun i : S => f i x
  let pad (z : S → U) (i : Fin k) := if h : i ∈ S then z ⟨i,h⟩ else d
  have e : (names (fun x => pad (G x))).card ≤ 2^(k/2*q) := by
    refine (Budget.names_comp G pad).trans (Budget.labels G ?_)
    rw [Fintype.card_fun,Fintype.card_coe]
    calc
      _ ≤ (2^q)^S.card := Nat.pow_le_pow_left u _
      _ ≤ (2^q)^(k/2) := Nat.pow_le_pow_right (by positivity) a
      _ = _ := by rw [← pow_mul,Nat.mul_comm]
  refine ⟨fun x _ => pad (G x),(Budget.left e).relax le_rfl (Nat.zero_le _),?_⟩
  intro w
  refine ⟨fun y i => if h : i ∈ S then w i else g ⟨i,h⟩ y,?_⟩
  intro x y t b
  subst w
  funext i
  by_cases h : i ∈ S
  · simpa only [pad,G,dite_eq_left h] using ef ⟨i,h⟩ x y t
  simpa only [dite_eq_right h] using eg ⟨i,h⟩ x y t

end Gather

end PolylogExtractors.SplitState

end

/-! ## Grouping all reports at a leaf and retaining one state -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Gather
variable {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U] [Nonempty U] {q k : ℕ}

variable {T : Type} {H : X → Y → T} {F : X → Y → Bundle k U} {r : ℕ}

theorem share (h : ∀ i, Held H (fun x y => F x y i))
    (L : Budget H r r) (u : Fintype.card U ≤ 2^q) :
    ∃ J : X → Y → T × Bundle k U,
      Budget J (r+k/2*q) (r+k/2*q) ∧ (∀ x y, (J x y).1 = H x y) ∧ Held J F := by
  have e (t : T) : ∃ J : X → Y → Bundle k U, Budget J (k/2*q) (k/2*q) ∧
      ∀ w, (∃ v : X → Bundle k U, ∀ x y, H x y = t → J x y = w → F x y = v x) ∨
           (∃ v : Y → Bundle k U, ∀ x y, H x y = t → J x y = w → F x y = v y) := by
    let S := univ.filter fun i => ∃ f : X → U, ∀ x y, H x y = t → F x y i = f x
    have left : ∀ i ∈ S, ∃ f : X → U, ∀ x y, H x y = t → F x y i = f x :=
      fun _ b => (mem_filter.mp b).2
    have right : ∀ i ∉ S, ∃ f : Y → U, ∀ x y, H x y = t → F x y i = f y :=
      fun i b => (h i t).resolve_left fun g => b (mem_filter.mpr ⟨mem_univ _,g⟩)
    by_cases d : S.card ≤ k/2
    · obtain ⟨J,g,ok⟩ := send S d u (fun x y => H x y = t) F left right
      exact ⟨J,g,fun w => Or.inr (ok w)⟩
    have b : Sᶜ.card ≤ k/2 := by rw [card_compl,Fintype.card_fin]; omega
    obtain ⟨J,g,ok⟩ := send Sᶜ b u (fun y x => H x y = t) (fun y x => F x y)
      (fun i h => by
        obtain ⟨v,a⟩ := right i (mem_compl.mp h)
        exact ⟨v,fun y x => a x y⟩)
      (fun i h => by
        obtain ⟨v,a⟩ := left i (by simpa using h)
        exact ⟨v,fun y x => a x y⟩)
    refine ⟨_,g.turn,fun w => Or.inl ?_⟩
    obtain ⟨v,a⟩ := ok w
    exact ⟨v,fun x y => a y x⟩
  choose J a b using e
  refine ⟨_,L.thenRead a,fun _ _ => rfl,?_⟩
  rintro ⟨t,w⟩
  rcases b t w with ⟨v,g⟩|⟨v,g⟩
  · left
    refine ⟨v,fun x y d => ?_⟩
    obtain ⟨e,f⟩ := Prod.mk.inj d
    subst t
    exact g x y rfl f
  right
  refine ⟨v,fun x y d => ?_⟩
  obtain ⟨e,f⟩ := Prod.mk.inj d
  subst t
  exact g x y rfl f

end Gather

end PolylogExtractors.SplitState

end

/-! ## Accumulating the first disagreement in an ordered list -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Code
variable {n m t c h : ℕ} {δ : ℝ} {D : Decoder n m} {E : Encoder n m t}
    {T : Type} [Fintype T] {H : Word n → Word n → T}

/-- Encoded and uniform expected charges sum to at most δ for every message. -/
@[expose] def Toll (E : Encoder n m t) (P : Table n ℝ) (δ : ℝ) :=
  ∀ z, sample E z P + ambient P ≤ δ

/-- A nonnegative charge that is at least one wherever the two tables differ. -/
@[expose] def agrees {U : Type} (F G : Table n U) (P : Table n ℝ) :=
  ∀ x y, 0 ≤ P x y ∧ (F x y ≠ G x y → 1 ≤ P x y)

theorem Toll.add {P Q : Table n ℝ} {ε : ℝ} (a : Toll E P δ) (b : Toll E Q ε) :
    Toll E (fun x y => P x y + Q x y) (δ+ε) := by
  intro z
  unfold sample ambient
  simp only [Avg.add]
  rw [add_add_add_comm]
  exact add_le_add (a z) (b z)

theorem agrees.more {U V : Type} {P Q : Table n ℝ} {F G : Table n U} {J K : Table n V}
    (a : agrees F G P) (b : agrees J K Q) {Z : Type} {S T : Table n Z}
    (e : ∀ x y, F x y = G x y → J x y = K x y → S x y = T x y) :
    agrees S T (fun x y => P x y + Q x y) := by
  intro x y
  obtain ⟨p,r⟩ := a x y
  obtain ⟨q,t⟩ := b x y
  refine ⟨add_nonneg p q,fun d => ?_⟩
  by_cases u : F x y = G x y
  · exact (t (fun w => d (e x y u w))).trans (le_add_of_nonneg_left p)
  exact (r u).trans (le_add_of_nonneg_right q)

theorem agrees.change {U : Type} {P : Table n ℝ} {F G : Table n U} (a : agrees F G P)
    (S : Table n (U → ℝ)) (h : ∀ x y, unitTest (S x y)) (x y : Word n) :
    |S x y (F x y) - S x y (G x y)| ≤ P x y := by
  by_cases e : F x y = G x y
  · rw [e,sub_self,abs_zero]
    exact (a x y).1
  refine le_trans ?_ ((a x y).2 e)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (h _ _ _).1).trans (h _ _ _).2,
    (sub_le_self _ (h _ _ _).1).trans (h _ _ _).2⟩

end Code

end PolylogExtractors.SplitState

end

/-! ## Each modified report costs at most three error units -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Code
variable {n m t c h : ℕ} {δ : ℝ} {D : Decoder n m} {E : Encoder n m t}
    {T : Type} [Fintype T] {H : Word n → Word n → T}

variable {r : ℕ}

theorem Simulate.weaken (s : Simulate D c h δ) {ε : ℝ} (b : δ ≤ ε) : Simulate D c h ε := by
  intro T i H r L h f
  obtain ⟨I,k,J,d,y,a,e,l,u⟩ := s L h f
  exact ⟨I,k,J,d,y,a,e,l,u.trans b⟩

theorem extension (s : Screen E D c δ) (q : Simulate D c h δ)
    (L : Budget H r r) (e : r+13*h ≤ c) (f : T → LocalMaps n) :
    ∃ (I : Type) (_ : Fintype I) (J : Table n I) (prev : I → T) (M : Table n (Report m))
      (P : Table n ℝ), Budget J (r+13*h) (r+13*h) ∧ (∀ x y, prev (J x y) = H x y) ∧
      Held J M ∧ agrees (read D H f) M P ∧ Toll E P (3*δ) := by
  obtain ⟨I,k,J,d,y,a,g,l,u⟩ := q L (by omega) f
  refine ⟨I,k,J,d,_,fun x v => protest (y (J x v)) (read D H f x v),a,g,l,?_,?_⟩
  · intro x v
    simp only [protest,rewrite]
    by_cases b : y (J x v)
    · by_cases z : read D H f x v = some none <;> simp [b,z]
    simp [b]
  intro z
  let U := fun i => protest (m := m) (y i)
  have t : ∀ i, unitTest (U i) := by
    intro i w
    unfold U protest
    split <;> norm_num
  have w := s (a.relax e e) (f ∘ d) U t z
  have j : read D J (f ∘ d) = read D H f := by
    funext x y
    simp only [read,Function.comp_apply,g]
  rw [j] at w
  unfold U at w
  linarith only [w,u]

end Code

end PolylogExtractors.SplitState

end
