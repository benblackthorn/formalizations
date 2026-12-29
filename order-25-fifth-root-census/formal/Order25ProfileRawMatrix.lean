module

public import Order25ProfileRawTable
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Sum

/-! Express the fixed count using the matrix on the original phase coordinates. -/

public section
noncomputable section
namespace Order25.RowIncidence.Geometry.CountAct.Physical

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines.Orbit (Gamma Stable clock mass)

/-- The exact integer indexing of a rank certificate. Decoding is k first, s second.
Columns 0 through 19 are f(s), b(k), j(s), h(k); the last 25 are the pullback minus identity. -/
@[expose] def matrixAt (π : Directions) (r : F → F) (a b : F) :
    Matrix (Fin 25) (Fin 45) F :=
  Matrix.of fun i j =>
    let k : F := (i.val/5 : ℕ)
    let s : F := (i.val%5 : ℕ)
    let sk := r s
    let kk := a*k+b
    let p := 5*kk.val+sk.val
    let c := j.val
    if c < 5 then (if c=s.val then (1:F) else 0)
    else if c < 10 then (if c-5=k.val then (1:F) else 0)
    else if c < 15 then (if c-10=s.val then k else 0)
    else if c < 20 then (if c-15=k.val then π k s else 0)
    else (if c-20=p then (1:F) else 0) - (if c-20=i.val then (1:F) else 0)

private def slotAt (n : ℕ) : Slot := ((n/5 : ℕ),(n%5 : ℕ))
private def slotCode (p : Slot) : ℕ := 5*p.1.val+p.2.val

private def rowLabel : Fin 25 ≃ Slot where
  toFun i := slotAt i.val
  invFun p := Fin.ofNat 25 (slotCode p)
  left_inv := show ∀ i : Fin 25, Fin.ofNat 25 (slotCode (slotAt i.val)) = i by decide
  right_inv := show ∀ p : Slot, slotAt (Fin.ofNat 25 (slotCode p)).val = p by decide

private def decode (j : Fin 45) : Tape :=
  if j.val < 5 then .inl (j.val : F)
  else if j.val < 10 then .inr (.inl ((j.val-5 : ℕ) : F))
  else if j.val < 15 then .inr (.inr (.inl ((j.val-10 : ℕ) : F)))
  else if j.val < 20 then .inr (.inr (.inr (.inl ((j.val-15 : ℕ) : F))))
  else .inr (.inr (.inr (.inr (slotAt (j.val-20)))))

private def encode : Tape → Fin 45 :=
  Sum.elim (fun s => Fin.ofNat 45 s.val)
    (Sum.elim (fun k => Fin.ofNat 45 (5+k.val))
      (Sum.elim (fun s => Fin.ofNat 45 (10+s.val))
        (Sum.elim (fun k => Fin.ofNat 45 (15+k.val))
          (fun p => Fin.ofNat 45 (20+slotCode p)))))

private def colLabel : Fin 45 ≃ Tape where
  toFun := decode
  invFun := encode
  left_inv := show ∀ j : Fin 45, encode (decode j) = j by decide
  right_inv := show ∀ t : Tape, decode (encode t) = t by decide

private theorem digit {n : ℕ} (hn : n < 5) (x : F) :
    (n : F) = x ↔ n = x.val :=
  (show ∀ (i : Fin 5) (x : F), (i.val : F) = x ↔ i.val = x.val by decide) ⟨n,hn⟩ x

private theorem code_at {n : ℕ} (hn : n < 25) : slotCode (slotAt n) = n :=
  (show ∀ i : Fin 25, slotCode (slotAt i.val) = i.val by decide) ⟨n,hn⟩

private theorem slot_at {n : ℕ} (hn : n < 25) (p : Slot) :
    slotAt n = p ↔ n = slotCode p := by
  constructor
  · rintro rfl
    exact (code_at hn).symm
  · intro e
    rw [e]
    exact (show ∀ i : Slot, slotAt (slotCode i) = i by decide) p

private theorem bounds : ∀ j : Fin 45,
    (j.val < 10 → j.val-5 < 5) ∧ (j.val < 15 → j.val-10 < 5) ∧
    (j.val < 20 → j.val-15 < 5) ∧ j.val-20 < 25 := by decide

private theorem addresses (g : Gamma) (L : Labels) :
    matrixAt (read L) g.1 g.2.1.val g.2.2 =
      (table g L).submatrix rowLabel colLabel := by
  apply Matrix.ext
  intro i j
  let p := slotAt i.val
  let q : Slot := (clock g p.1,g.1 p.2)
  change (if j.val < 5 then (if j.val=p.2.val then (1:F) else 0)
    else if j.val < 10 then (if j.val-5=p.1.val then (1:F) else 0)
    else if j.val < 15 then (if j.val-10=p.2.val then p.1 else 0)
    else if j.val < 20 then (if j.val-15=p.1.val then (L p.1).val p.2 else 0)
    else (if j.val-20=slotCode q then (1:F) else 0) -
      (if j.val-20=i.val then (1:F) else 0)) = table g L p (decode j)
  unfold decode
  obtain ⟨b₁,b₂,b₃,b₄⟩ := bounds j
  by_cases c₀ : j.val < 5
  · simp only [ite_eq_left c₀]
    change _ = (if (j.val : F) = p.2 then (1:F) else 0)
    simp only [digit c₀]
  simp only [ite_eq_right c₀]
  by_cases c₁ : j.val < 10
  · simp only [ite_eq_left c₁]
    change _ = (if ((j.val-5 : ℕ) : F) = p.1 then (1:F) else 0)
    simp only [digit (b₁ c₁)]
  simp only [ite_eq_right c₁]
  by_cases c₂ : j.val < 15
  · simp only [ite_eq_left c₂]
    change _ = (if ((j.val-10 : ℕ) : F) = p.2 then p.1 else 0)
    simp only [digit (b₂ c₂)]
  simp only [ite_eq_right c₂]
  by_cases c₃ : j.val < 20
  · simp only [ite_eq_left c₃]
    change _ = (if ((j.val-15 : ℕ) : F) = p.1 then (L p.1).val p.2 else 0)
    simp only [digit (b₃ c₃)]
  simp only [ite_eq_right c₃]
  change _ = (if slotAt (j.val-20) = q then (1:F) else 0) -
    (if slotAt (j.val-20) = slotAt i.val then (1:F) else 0)
  simp only [slot_at b₄,code_at i.isLt]

/-- A rank proof for this specific 25 by 45 physical matrix, on this same stable
actor, suffices for the fixed-fibre numerator. This is not the global Burnside average. -/
theorem mass_matrixAt (g : Gamma) (L : Labels) (hg : Stable g L) :
    mass g L = 5 ^ (25 - (matrixAt (read L) g.1 g.2.1.val g.2.2).rank) := by
  rw [addresses,Matrix.rank_submatrix,mass_table g L hg]

end Order25.RowIncidence.Geometry.CountAct.Physical
end
