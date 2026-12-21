module

public import PEExpandedTrial

public section
noncomputable section

/-! # Both disclosures for arbitrary independent sources -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Scheme

variable {v : Plan} {a : Bool} {n k m l d t : ℕ}

/-- The test sees one summand index, the joint observation and all actual reports. -/
theorem Sound.flat {r : Scheme v a} (h : r.Sound) (bit : LastBit) {X Y : Word v.k → Word v.n}
    (x : Function.Injective X) (y : Function.Injective Y)
    (A : Word v.k → Word v.k → Word v.obs) (hA : Observed A v.ρ) (f g : Changes v.n v.t)
    (R : Word v.k → Word v.k → Fin v.t → Option (Word (v.m+a.toNat)))
    (w : ∀ i j l, R i j l = if f l (X i)+g l (Y j) = X i+Y j then none
      else some (r.eval (f l (X i)+g l (Y j))))
    (T : Word v.k → Word v.obs → (Fin v.t → Option (Word (v.m+a.toNat))) →
      Word (v.m+a.toNat) → ℝ)
    (t : ∀ j u b z, 0 ≤ T j u b z ∧ T j u b z ≤ 1) :
    avg (fun i => avg fun j =>
      T j (A i j) (R i j) (r.eval (X i+Y j)) - avg (T j (A i j) (R i j))) ≤ v.eps := by
  have full : (Expanded.trial r X Y A f g).Full := by
    refine ⟨⟨h.setup,h.extra,x,y,h.hash⟩,hA,h.seed,?_⟩
    change v.m / 4 ≤ v.k
    have := h.setup.valid_m
    omega
  exact Expanded.flat bit full.good R w T t

variable {r : Scheme v a} {X Y : Word n → Word v.n} {p q : Word n → ℝ}
  {R : Word n → Word n → Fin v.t → Option (Word (v.m+a.toNat))}

theorem Sound.right (h : r.Sound) (bit : LastBit) (k : v.k ≤ n) (i : Function.Injective X)
    (j : Function.Injective Y) (b : Source p v.k) (c : Source q v.k)
    (A : Word n → Word n → Word v.obs) (hA : Observed A v.ρ) (f g : Changes n v.t)
    (w : ∀ x y l, R x y l = if X (f l x)+Y (g l y) = X x+Y y then none
      else some (r.eval (X (f l x)+Y (g l y)))) :
    distance p q (fun _ _ => 1) (fun x y => (y,A x y,R x y))
      (fun x y => r.eval (X x+Y y)) ≤ v.eps := by
  obtain ⟨T,d,t⟩ := TV.optimal p q (fun _ _ => 1) (fun x y => (y,A x y,R x y))
    (fun x y => r.eval (X x+Y y))
  have l : 2^v.k ≤ Fintype.card (Word n) := by
    rw [TV.card]
    exact Nat.pow_le_pow_right (by decide) k
  let V := fun x y => T (y,A x y,R x y) (r.eval (X x+Y y)) - avg (T (y,A x y,R x y))
  obtain ⟨P,Q,u,s,e⟩ := Supports.select2 p q b c l l V
  rw [← t,TV.score]
  simp only [mul_one]
  apply e.trans
  let F : Changes v.n v.t := fun l z => X (f l (Function.invFun X z))
  let G : Changes v.n v.t := fun l z => Y (g l (Function.invFun Y z))
  refine h.flat bit (i.comp u) (j.comp s) (fun x y => A (P x) (Q y))
    (fun z => JointCells.pull_level (hA z) P Q) F G (fun x y => R (P x) (Q y)) ?_
    (fun y z a => T (Q y,z,a)) (fun _ _ _ _ => d _ _)
  intro x y l
  rw [w]
  simp only [F,G,Function.comp_apply,Function.leftInverse_invFun i (P x),
    Function.leftInverse_invFun j (Q y)]

theorem Sound.both (h : r.Sound) (bit : LastBit) (k : v.k ≤ n) (i : Function.Injective X)
    (j : Function.Injective Y) (b : Source p v.k) (c : Source q v.k)
    (A : Word n → Word n → Word v.obs) (hA : Observed A v.ρ)
    (f g : Changes n v.t) (mode : Mode)
    (F : Word n × Word n → Word (v.m+a.toNat))
    (u : ∀ x y, F (read mode x y) = r.eval (X x+Y y))
    (d : ∀ x y z w, read mode x y = read mode z w ↔ X x+Y y = X z+Y w) :
    changeError mode p q A f g F ≤ v.eps := by
  simp only [changeError,u]
  apply max_le
  · rw [TV.flip]
    have t : (fun y x => r.eval (X x+Y y)) = fun y x => r.eval (Y y+X x) :=
      funext fun _ => funext fun _ => congrArg _ (add_comm _ _)
    rw [t]
    refine h.right bit k j i c b (fun y x => A x y) (fun z => (hA z).flip) g f ?_
    intro y x l
    simp only [reports,d,u,add_comm (Y _)]
  refine h.right bit k i j b c A hA f g ?_
  intro x y l
  simp only [reports,d,u]

end PolylogExtractors.JointChanges.Scheme

end
