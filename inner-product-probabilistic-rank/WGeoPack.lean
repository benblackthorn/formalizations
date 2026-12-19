module

public import WGeoLayout

/-! # Packing parallel wire blocks into a grid board -/

public section
noncomputable section

open Classical OAI.NumberTheory.Transcendence.Tensor
namespace WalshRank.Bridge.Grid

private theorem dist_self_neg (v : Plane) : dist v (-v) = 2 * ‖v‖ := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul]
  norm_num

/-- Block of ten `A`-alphabet wires: one `P` to `-P`, one `Q` to `-Q`, and eight `D` to `-D`. -/
def links (P Q D : Plane) (A : Type) [Fintype A] [Nonempty A] : Wires Plane where
  E := Bool ⊕ (Bool × Bool × Bool)
  src := fun
    | Sum.inl false => P
    | Sum.inl true => Q
    | Sum.inr _ => D
  dst := fun
    | Sum.inl false => -P
    | Sum.inl true => -Q
    | Sum.inr _ => -D
  alphabet := fun _ => A

theorem links_cost (P Q D : Plane) (A : Type) [Fintype A] [Nonempty A] :
    (links P Q D A).cost = bulk P Q D * bits A := by
  unfold Wires.cost links bulk
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, dist_self_neg]
  push_cast
  ring

/-- Regroups an `r × m` family of `links P Q D A` wire assignments into `Board (Fin m → A) r`. -/
def pack {P Q D : Plane} {A : Type} [Fintype A] [Nonempty A] {r m : ℕ}
    (x : Fin r × Fin m → (links P Q D A).Index) : Board (Fin m → A) r :=
  (fun i =>
    ((fun j => (x (i, j) (Sum.inl false)).1, fun j => (x (i, j) (Sum.inl false)).2),
     (fun j => (x (i, j) (Sum.inl true)).1, fun j => (x (i, j) (Sum.inl true)).2)),
   fun l =>
    (((fun j => (x (l.2, j) (Sum.inr (l.1, false, false))).1,
       fun j => (x (l.2, j) (Sum.inr (l.1, false, true))).1),
      (fun j => (x (l.2, j) (Sum.inr (l.1, true, false))).1,
       fun j => (x (l.2, j) (Sum.inr (l.1, true, true))).1)),
     ((fun j => (x (l.2, j) (Sum.inr (l.1, false, false))).2,
       fun j => (x (l.2, j) (Sum.inr (l.1, false, true))).2),
      (fun j => (x (l.2, j) (Sum.inr (l.1, true, false))).2,
       fun j => (x (l.2, j) (Sum.inr (l.1, true, true))).2))))

theorem pack_local (P Q D : Plane) (A : Type) [Fintype A] [Nonempty A] (r m : ℕ) :
    (Layout.pi (fun _ : Fin r × Fin m => (links P Q D A).layout)).Local
      (frame P Q D (Fin m → A) r) (pack (P:=P) (Q:=Q) (D:=D)) := by
  intro s x y h
  constructor
  · intro i
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro hs
      funext j
      exact (h (i, j) (Sum.inl false)).1 hs
    · intro hs
      funext j
      exact (h (i, j) (Sum.inl false)).2 hs
    · intro hs
      funext j
      exact (h (i, j) (Sum.inl true)).1 hs
    · intro hs
      funext j
      exact (h (i, j) (Sum.inl true)).2 hs
  · intro l
    constructor
    · intro hs
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · funext j; exact (h (l.2, j) (Sum.inr (l.1, false, false))).1 hs
      · funext j; exact (h (l.2, j) (Sum.inr (l.1, false, true))).1 hs
      · funext j; exact (h (l.2, j) (Sum.inr (l.1, true, false))).1 hs
      · funext j; exact (h (l.2, j) (Sum.inr (l.1, true, true))).1 hs
    · intro hs
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · funext j; exact (h (l.2, j) (Sum.inr (l.1, false, false))).2 hs
      · funext j; exact (h (l.2, j) (Sum.inr (l.1, false, true))).2 hs
      · funext j; exact (h (l.2, j) (Sum.inr (l.1, true, false))).2 hs
      · funext j; exact (h (l.2, j) (Sum.inr (l.1, true, true))).2 hs

private theorem prod_wire_eq_ite {ι X : Type} [Fintype ι] (f : ι → X × X) :
    (∏ i : ι, wire X ℂ (f i)) = if ∀ i, (f i).1 = (f i).2 then 1 else 0 := by
  by_cases h : ∀ i, (f i).1 = (f i).2
  · simp [wire, h]
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [wire, hi])

private theorem ite_one_zero_mul (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)] :
    (if p then (1 : ℂ) else 0) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem pack_identity (P Q D : Plane) (A : Type) [Fintype A] [Nonempty A] (r m : ℕ)
    (x : Fin r × Fin m → (links P Q D A).Index) :
    identityBoard (Fin m → A) r (pack (P:=P) (Q:=Q) (D:=D) x) =
      ∏ h, (links P Q D A).tensor ℂ (x h) := by
  have hrhs :
      (∏ h, (links P Q D A).tensor ℂ (x h)) =
        if ∀ (h : Fin r × Fin m) (e : (links P Q D A).E), (x h e).1 = (x h e).2 then 1 else 0 := by
    simp only [Wires.tensor, tpi, wire, Finset.prod_boole, Finset.mem_univ, forall_const]
  have hlhs :
      identityBoard (Fin m → A) r (pack (P:=P) (Q:=Q) (D:=D) x) =
        if ((∀ i : Fin r,
              ((pack (P:=P) (Q:=Q) (D:=D) x).1 i).1.1 = ((pack (P:=P) (Q:=Q) (D:=D) x).1 i).1.2) ∧
            (∀ i : Fin r,
              ((pack (P:=P) (Q:=Q) (D:=D) x).1 i).2.1 = ((pack (P:=P) (Q:=Q) (D:=D) x).1 i).2.2)) ∧
            ∀ l : Line r,
              ((pack (P:=P) (Q:=Q) (D:=D) x).2 l).1 = ((pack (P:=P) (Q:=Q) (D:=D) x).2 l).2 then
          1
        else 0 := by
    simp only [identityBoard, straight, Finset.prod_mul_distrib, prod_wire_eq_ite]
    rw [ite_one_zero_mul, ite_one_zero_mul]
  rw [hlhs, hrhs]
  congr 1
  apply propext
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩ ⟨i, j⟩ e
    cases e with
    | inl b =>
      cases b
      · exact congrFun (h1 i) j
      · exact congrFun (h2 i) j
    | inr t =>
      rcases t with ⟨b, b1, b2⟩
      have hl := h3 (b, i)
      cases b1 <;> cases b2
      · exact congrFun (congrArg (fun u => u.1.1) hl) j
      · exact congrFun (congrArg (fun u => u.1.2) hl) j
      · exact congrFun (congrArg (fun u => u.2.1) hl) j
      · exact congrFun (congrArg (fun u => u.2.2) hl) j
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      exact funext fun j => h (i, j) (Sum.inl false)
    · intro i
      exact funext fun j => h (i, j) (Sum.inl true)
    · intro l
      exact Prod.ext
        (Prod.ext (funext fun j => h (l.2, j) (Sum.inr (l.1, false, false)))
          (funext fun j => h (l.2, j) (Sum.inr (l.1, false, true))))
        (Prod.ext (funext fun j => h (l.2, j) (Sum.inr (l.1, true, false)))
          (funext fun j => h (l.2, j) (Sum.inr (l.1, true, true))))

end WalshRank.Bridge.Grid
