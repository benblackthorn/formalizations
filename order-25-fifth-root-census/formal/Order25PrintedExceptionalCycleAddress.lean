module

import Order25GapPairPhysical

public import Order25GapPairLiteralStatement
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Order25GapPairData

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Field.ZMod

/-! Parametrize the cycles of the exceptional profile and match their labels to the ordered
blocks. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapData.ExceptionalSpectrum
open GapPair renaming port_involution → undo_port

open GapPair (port)
/-- Labels for the two unmixed families and the mixed cycles of length five. -/
abbrev FiveTag := (F × Fin 4) ⊕ ((F × Fin 4) ⊕ (Fin 4 × Fin 4))
/-- Labels for the 32 mixed cycles of length ten, with two choices per pair of indices. -/
abbrev TenTag := Fin 4 × Fin 4 × Bool
/-- A cycle label and a position on its cycle of length one, five or ten. -/
abbrev CycleState := (Fin 1 × Axis) ⊕ ((Fin 5 × FiveTag) ⊕ (Fin 10 × TenTag))

/-- This is the actual ordered, unit-one, unweighted mate successor.
The second frequency coordinate of Grid is the negative of the printed d. -/
@[expose] def literalStep (z : Grid) : Grid :=
  let s := z.1.1
  let k := z.1.2
  let x := z.2.1
  let e := z.2.2
  let r := port k (port k s+e)
  let j := k+x
  ((r,j),(x,port j r-port j s))

/-- Advance one position modulo the cycle length and preserve the cycle label. -/
@[expose] def cycleStep : CycleState → CycleState
  | .inl (t,z) => .inl (t,z)
  | .inr (.inl (t,z)) => .inr (.inl (finRotate 5 t,z))
  | .inr (.inr (t,z)) => .inr (.inr (finRotate 10 t,z))

private def literalBack (z : Grid) : Grid :=
  let s := z.1.1
  let k := z.1.2
  let x := z.2.1
  let e := z.2.2
  let j := k-x
  let r := port k (port k s-e)
  ((r,j),(x,port j s-port j r))

private def unitAt (i : Fin 4) : F := (i.val+1 : ℕ)
private def unitLabel (x : F) : Fin 4 :=
  ⟨(x.val-1)%4,Nat.mod_lt _ (by decide)⟩
private def nononeAt (i : Fin 4) : F := if i=0 then 0 else unitAt i
private def nononeLabel (b : F) : Fin 4 := if b=0 then 0 else unitLabel b

private def smallInverse (x : F) : F :=
  if x=1 then 1 else if x=2 then 3 else if x=3 then 2 else if x=4 then 4 else 0

private def pair02 (b : F) : Bool := decide (b=0 ∨ b=2)
private def seedD (b : F) (side : Bool) : F :=
  if side then if pair02 b then 3 else 2 else 1

private def inSecondPair (b d : F) : Bool :=
  if pair02 b then decide (d=3 ∨ d=4) else decide (d=2 ∨ d=4)

private def mixedHome (b d x : F) : Grid := ((b-d,4+x),(x,-d))

private def fiveHome : FiveTag → Grid
  | .inl (k,d) => ((0,k),(0,-unitAt d))
  | .inr (.inl (s,x)) => ((s,0),(unitAt x,0))
  | .inr (.inr (x,d)) => mixedHome 1 (unitAt d) (unitAt x)

private def tenHome (z : TenTag) : Grid :=
  let b := nononeAt z.2.1
  mixedHome b (seedD b z.2.2) (unitAt z.1)

private def go (f : Grid → Grid) : ℕ → Grid → Grid
  | 0,z => z
  | n+1,z => f (go f n z)

private def decode : CycleState → Grid
  | .inl (_, (s,k)) => ((s,k),(0,0))
  | .inr (.inl (t,z)) => go literalStep t.val (fiveHome z)
  | .inr (.inr (t,z)) => go literalStep t.val (tenHome z)

private def index5 (t : F) : Fin 5 := ⟨t.val,ZMod.val_lt t⟩

private def index10 (t : F) (second : Bool) : Fin 10 :=
  ⟨t.val+(if second then 5 else 0),by
    have h := ZMod.val_lt t
    cases second <;> simp <;> omega⟩

private def encode (z : Grid) : CycleState :=
  let s := z.1.1
  let k := z.1.2
  let x := z.2.1
  let d := -z.2.2
  if x=0 then
    if d=0 then .inl (0,(s,k))
    else .inr (.inl (index5 (-port k s * smallInverse d),.inl (k,unitLabel d)))
  else if d=0 then .inr (.inl (index5 (k*smallInverse x),.inr (.inl (s,unitLabel x))))
  else
    let t := (k-4)*smallInverse x-1
    let p := go literalBack t.val z
    let d₀ := -p.2.2
    let b := p.1.1+d₀
    if b=1 then .inr (.inl (index5 t,.inr (.inr (unitLabel x,unitLabel d₀))))
    else let side := inSecondPair b d₀
         .inr (.inr (index10 t (decide (d₀≠seedD b side)),(unitLabel x,nononeLabel b,side)))

/- Move through the four ordinary layers symbolically.  The only finite
checks below have at most two field coordinates or a single Fin 4 tag. -/
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

private theorem port_zero : ∀ k : F, port k 0 = 0 := by decide
private theorem regular : ∀ k : F, k ≠ 4 → ∀ s : F, port k s = s := by decide
private theorem inv_unit : ∀ x : F, x ≠ 0 → smallInverse x*x = 1 := by decide
private theorem unit_live : ∀ x : Fin 4, unitAt x ≠ 0 := by decide
private theorem unit_read : ∀ x : F, x ≠ 0 → unitAt (unitLabel x) = x := by decide
private theorem label_read : ∀ b : F, b ≠ 1 → nononeAt (nononeLabel b) = b := by decide

private theorem go_sum (i j : ℕ) (z : Grid) :
    go literalStep (i+j) z = go literalStep i (go literalStep j z) := by
  induction i with
  | zero => rw [zero_add]; rfl
  | succ i h =>
    rw [Nat.succ_add]
    change literalStep (go literalStep (i+j) z) =
      literalStep (go literalStep i (go literalStep j z))
    rw [h]

private theorem back_step (z : Grid) : literalStep (literalBack z) = z := by
  rcases z with ⟨⟨s,k⟩,⟨x,e⟩⟩
  have undo (a b : F) : a + (b - a) = b := by ring
  have undo' (a b : F) : a - (a - b) = b := by ring
  simp only [literalStep,literalBack,undo,undo_port,sub_add_cancel,undo']

private theorem back_go (n : ℕ) (z : Grid) :
    go literalStep n (go literalBack n z) = z := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [go_sum n 1]
    change go literalStep n (literalStep (literalBack (go literalBack n z))) = z
    rw [back_step,h]

private theorem vertical_step (k a d : F) :
    literalStep ((port k a,k),(0,-d)) = ((port k (a-d),k),(0,-d)) := by
  have gain : a-d-a = -d := by ring
  simp only [literalStep,add_zero,undo_port,← sub_eq_add_neg,gain]

private theorem vertical_walk (k d : F) (n : ℕ) :
    go literalStep n ((0,k),(0,-d)) = ((port k (-((n:F)*d)),k),(0,-d)) := by
  induction n with
  | zero => simp only [go,Nat.cast_zero,zero_mul,neg_zero,port_zero]
  | succ n ih =>
    have eq : -((n:F)*d)-d = -((↑(n+1):F)*d) := by rw [Nat.cast_succ]; ring
    rw [go,ih,vertical_step,eq]

private theorem horizontal_walk (s x : F) (n : ℕ) :
    go literalStep n ((s,0),(x,0)) = ((s,(n:F)*x),(x,0)) := by
  induction n with
  | zero => simp only [go,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [go,ih]
    simp only [literalStep,add_zero,undo_port,sub_self,Nat.cast_succ,add_mul,one_mul]

private theorem vertical_read (s k d : F) (n : d ≠ 0) :
    decode (encode ((s,k),(0,-d))) = ((s,k),(0,-d)) := by
  have exact_s : -((-port k s * smallInverse d)*d) = port k s := by
    rw [mul_assoc,inv_unit d n,mul_one,neg_neg]
  simp only [encode,neg_neg,ite_true,ite_eq_right n,decode,index5,fiveHome,unit_read d n,
    vertical_walk,ZMod.natCast_zmod_val,exact_s,undo_port]

private theorem horizontal_read (s k x : F) (n : x ≠ 0) :
    decode (encode ((s,k),(x,0))) = ((s,k),(x,0)) := by
  have exact_k : k * smallInverse x * x = k := by rw [mul_assoc,inv_unit x n,mul_one]
  simp only [encode,neg_zero,ite_eq_right n,ite_true,decode,index5,fiveHome,unit_read x n,
    horizontal_walk,ZMod.natCast_zmod_val,exact_k]

/-- If both k and k+x are regular, the Fourier index d is unchanged. The stored coordinate is
−d. -/
private theorem regular_step (s k x d : F) (h : k ≠ 4) (j : k+x ≠ 4) :
    literalStep ((s,k),(x,-d)) = ((s-d,k+x),(x,-d)) := by
  have gain : s-d-s = -d := by ring
  simp only [literalStep,regular k h,regular (k+x) j,← sub_eq_add_neg,gain]

private theorem enter_last (b d k x : F) (h : k ≠ 4) (j : k+x = 4) :
    literalStep ((b+d,k),(x,-d)) = ((b,4),(x,port 4 b - port 4 (b+d))) := by
  simp only [literalStep,regular k h,← sub_eq_add_neg,add_sub_cancel_right,j]

/-- The first return on the layer 4+x in terms of the Fourier index d. -/
private def returnDigit (b d : F) : F :=
  b - port 4 (2 * port 4 b - port 4 (b+d))

private theorem leave_last (b d x : F) (h : 4+x ≠ 4) :
    literalStep ((b,4),(x,port 4 b - port 4 (b+d))) = mixedHome b (returnDigit b d) x := by
  have read : port 4 b + (port 4 b - port 4 (b+d)) =
      2 * port 4 b - port 4 (b+d) := by ring
  have undo (a c : F) : a - (a - c) = c := by ring
  simp only [literalStep,read,regular (4+x) h,mixedHome,returnDigit,undo,neg_sub]

private theorem at_five (b d x : F) (n : x ≠ 0) :
    go literalStep 5 (mixedHome b d x) = mixedHome b (returnDigit b d) x := by
  have layers : ∀ u : F, u ≠ 0 →
      4+u ≠ 4 ∧ 4+u+u ≠ 4 ∧ 4+u+u+u ≠ 4 ∧ 4+u+u+u+u ≠ 4 ∧ 4+u+u+u+u+u = 4 := by decide
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := layers x n
  have down : ∀ a c : F, a-c-c-c-c = a+c := by decide
  change literalStep (literalStep (literalStep (literalStep
    (literalStep ((b-d,4+x),(x,-d)))))) = _
  rw [regular_step _ _ _ _ h₁ h₂,regular_step _ _ _ _ h₂ h₃,
    regular_step _ _ _ _ h₃ h₄,down b d,enter_last _ _ _ _ h₄ h₅,leave_last _ _ _ h₁]

/-- On nonzero d the pairings are (12)(34), identity and (13)(24). -/
private def pairedDigit (b d : F) : F :=
  if d = 0 ∨ b = 1 then d
  else if b = 0 ∨ b = 2 then
    if d = 1 then 2 else if d = 2 then 1 else if d = 3 then 4 else 3
  else if d = 1 then 3 else if d = 3 then 1 else if d = 2 then 4 else 2

private theorem return_table : ∀ b d : F, returnDigit b d = pairedDigit b d := by decide

private theorem neutral_return (d : F) : returnDigit 1 d = d := by
  rw [return_table]
  simp [pairedDigit]

private theorem return_twice (b d : F) : returnDigit b (returnDigit b d) = d := by
  simp only [return_table]
  exact (by decide : ∀ a c : F, pairedDigit a (pairedDigit a c) = c) b d

private theorem at_ten (b d x : F) (n : x ≠ 0) :
    go literalStep 10 (mixedHome b d x) = mixedHome b d x := by
  rw [show 10 = (5:ℕ)+5 from rfl,go_sum,at_five _ _ _ n,at_five _ _ _ n,return_twice]

private theorem second_digit :
    ∀ b d : F, b ≠ 1 → d ≠ 0 →
      let seed := seedD b (inSecondPair b d)
      d ≠ seed → returnDigit b seed = d := by decide

private theorem choose_half (b d x seed : F) (n : x ≠ 0)
    (pair : d ≠ seed → returnDigit b seed = d) :
    go literalStep (if decide (d ≠ seed) then 5 else 0) (mixedHome b seed x) =
      mixedHome b d x := by
  by_cases h : d = seed
  · subst d
    simp [go]
  · rw [ite_eq_left (decide_eq_true h),at_five _ _ _ n,pair h]

/-- Going back n steps changes k by −nx, preserves x and keeps the Fourier index nonzero when
it starts nonzero. -/
private theorem back_layer (n : ℕ) (s k x d : F) (hd : d ≠ 0) :
    ∃ u v : F, v ≠ 0 ∧
      go literalBack n ((s,k),(x,-d)) = ((u,k-(n:F)*x),(x,-v)) := by
  induction n with
  | zero =>
    exact ⟨s,d,hd,by simp only [go,Nat.cast_zero,zero_mul,sub_zero]⟩
  | succ n ih =>
    obtain ⟨u,v,nv,e⟩ := ih
    let j := k - (n:F)*x
    let r := port j (port j u - -v)
    let w := port (j-x) r - port (j-x) u
    have live : w ≠ 0 := by
      intro h
      have hu := congrArg (port (j-x)) (sub_eq_zero.mp h)
      rw [undo_port,undo_port] at hu
      have hu' : port j (port j (port j u - -v)) = port j u := congrArg (port j) hu
      rw [undo_port,sub_neg_eq_add] at hu'
      have lost : port j u + v = port j u + 0 := hu'.trans (add_zero _).symm
      exact nv (add_left_cancel lost)
    have next : k - (↑(n+1):F)*x = j-x := by
      dsimp [j]
      rw [Nat.cast_succ]
      ring
    refine ⟨r,w,live,?_⟩
    rw [go,e,next]
    change ((r,j-x),(x,port (j-x) u - port (j-x) r)) = ((r,j-x),(x,-w))
    dsimp [w]
    rw [neg_sub]

private def mixedCode (x b d t : F) : CycleState :=
  if b=1 then .inr (.inl (index5 t,.inr (.inr (unitLabel x,unitLabel d))))
  else let side := inSecondPair b d
       .inr (.inr (index10 t (decide (d≠seedD b side)),(unitLabel x,nononeLabel b,side)))

private theorem read_code (x b d t : F) (hx : x ≠ 0) (hd : d ≠ 0) :
    decode (mixedCode x b d t) = go literalStep t.val (mixedHome b d x) := by
  by_cases hb : b = 1
  · subst b
    simp only [mixedCode,ite_true,decode,index5,fiveHome,unit_read x hx,unit_read d hd]
  · simp only [mixedCode,ite_eq_right hb,decode,index10,tenHome,unit_read x hx,label_read b hb]
    rw [go_sum]
    exact congrArg (go literalStep t.val)
      (choose_half b d x _ hx (second_digit b d hb hd))

private theorem mixed_read (s k x d : F) (hx : x ≠ 0) (hd : d ≠ 0) :
    decode (encode ((s,k),(x,-d))) = ((s,k),(x,-d)) := by
  let t := (k-4)*smallInverse x-1
  have home : k - (t.val:F)*x = 4+x := by
    rw [ZMod.natCast_zmod_val]
    dsimp [t]
    rw [sub_mul,mul_assoc,inv_unit x hx]
    ring
  obtain ⟨u,v,hv,p⟩ := back_layer t.val s k x d hd
  rw [home] at p
  have q : go literalBack t.val ((s,k),(x,-d)) = mixedHome (u+v) v x := by
    simpa only [mixedHome,add_sub_cancel_right] using p
  have read : encode ((s,k),(x,-d)) = mixedCode x (u+v) v t := by
    dsimp [t] at p
    simp only [encode,neg_neg,ite_eq_right hx,ite_eq_right hd,p,mixedCode,t]
  rw [read,read_code _ _ _ _ hx hv,← q,back_go]

private theorem decode_encode : ∀ z : Grid, decode (encode z)=z := by
  rintro ⟨⟨s,k⟩,⟨x,e⟩⟩
  by_cases hx : x = 0
  · subst x
    by_cases he : e = 0
    · subst e
      simp only [encode,neg_zero,ite_true,decode]
    · simpa only [neg_neg] using vertical_read s k (-e) (neg_ne_zero.mpr he)
  by_cases he : e = 0
  · subst e
    exact horizontal_read s k x hx
  simpa only [neg_neg] using mixed_read s k x (-e) hx (neg_ne_zero.mpr he)

private theorem encode_decode : ∀ z : CycleState, encode (decode z)=z := by
  have hc : Fintype.card CycleState ≤ Fintype.card Grid := by
    change Fintype.card CycleState ≤ Fintype.card (Axis × Axis)
    simp only [CycleState, FiveTag, TenTag, Axis, F, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, ZMod.card]; decide
  exact Function.LeftInverse.rightInverse_of_card_le (f := decode) (g := encode) decode_encode hc

private theorem five_close (z : FiveTag) : go literalStep 5 (fiveHome z) = fiveHome z := by
  have five : ((5:ℕ):F) = 0 := by decide
  rcases z with ⟨k,d⟩ | (⟨s,x⟩ | ⟨x,d⟩)
  · change go literalStep 5 ((0,k),(0,-unitAt d)) = ((0,k),(0,-unitAt d))
    rw [vertical_walk,five,zero_mul,neg_zero,port_zero]
  · change go literalStep 5 ((s,0),(unitAt x,0)) = ((s,0),(unitAt x,0))
    rw [horizontal_walk,five,zero_mul]
  · change go literalStep 5 (mixedHome 1 (unitAt d) (unitAt x)) =
      mixedHome 1 (unitAt d) (unitAt x)
    rw [at_five _ _ _ (unit_live x),neutral_return]

private theorem ten_close (z : TenTag) : go literalStep 10 (tenHome z) = tenHome z := by
  unfold tenHome
  exact at_ten _ _ _ (unit_live _)

private theorem rotate_step (n : ℕ) (u : Grid) (seam : go literalStep (n+1) u = u)
    (i : Fin (n+1)) :
    literalStep (go literalStep i.val u) = go literalStep (finRotate (n+1) i).val u := by
  rcases i with ⟨j,h⟩
  by_cases h' : j < n
  · rw [finRotate_of_lt h']; rfl
  · have e : j = n := by omega
    subst j
    rw [finRotate_last']
    exact seam

private theorem decode_step : ∀ z : CycleState,
    literalStep (decode z)=decode (cycleStep z) := by
  rintro (⟨_,s,k⟩ | (⟨t,z⟩ | ⟨t,z⟩))
  · simp only [decode,cycleStep,literalStep,add_zero,undo_port,sub_self]
  · exact rotate_step 4 _ (five_close z) t
  · exact rotate_step 9 _ (ten_close z) t

/-- Identify cycle labels and positions with the original 625 sites. -/
def originalCycleAddress : CycleState ≃ Grid where
  toFun := decode
  invFun := encode
  left_inv := encode_decode
  right_inv := decode_encode

theorem original_cycle_step (z : CycleState) :
    literalStep (originalCycleAddress z)=originalCycleAddress (cycleStep z) :=
  decode_step z

theorem cycle_block_labels :
    Fintype.card Axis=25 ∧ Fintype.card FiveTag=56 ∧ Fintype.card TenTag=32 := by decide

end LegendrePairs.Order25.FifthCensus.GapData.ExceptionalSpectrum
end
