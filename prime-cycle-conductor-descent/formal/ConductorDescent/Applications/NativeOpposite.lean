module

public import ConductorDescent.Applications.NativeRows

/-!
# The opposite of a lag histogram

Negating a lag reverses each edge and negates its digit increase.
After this change the targets for complementary bins are six at
digit zero and eight at every other digit.
-/

public section

namespace ConductorDescent.Nineteen.Columns

theorem hist_neg (u : Word) (t : ZMod 19) (d : ZMod 5) :
    hist u (-t) d = hist u t (-d) := by
  rw [hist, hist, ← Equiv.sum_comp (Equiv.addRight t)
    (fun i => if u (i + -t) - u i = d then (1 : ℕ) else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if u (i+t + -t) - u (i+t) = d then 1 else 0 : ℕ) =
    if u (i+t) - u i = -d then 1 else 0
  have he : u (i+t) - u i = -d ↔ u i - u (i+t) = d := by rw [← neg_sub, neg_inj]
  simp only [add_neg_cancel_right, he]

theorem paired_swap {u v : Word} (h : Paired u v) : Paired v u := by
  intro t ht d
  have he := h (-t) (neg_ne_zero.mpr ht) d
  rwa [neg_neg, Nat.add_comm (hist u (-t) d)] at he

/-- Three low bits after subtracting a bin from six or eight. -/
@[expose]
def minusBit (z : Bool) (f : ℕ → Bool) (k : ℕ) : Bool :=
  if k == 0 then f 0 else
  if k == 1 then if z then !(f 1 ^^ f 0) else f 1 ^^ f 0
  else if z then !(f 2 ^^ (f 0 && f 1)) else f 2 ^^ (f 0 || f 1)

theorem minus_bit {x y j : ℕ} {z : Bool} (hj : j < 3)
    (h : x + y + (if z then 2 else 0) = 8) :
    x.testBit j = minusBit z y.testBit j := by
  have ht : ∀ a b : Fin 9, ∀ k : Fin 3, ∀ c : Bool,
      a.val + b.val + (if c then 2 else 0) = 8 →
        a.val.testBit k.val = minusBit c b.val.testBit k.val := by decide +kernel
  exact ht ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨j, hj⟩ z h

end ConductorDescent.Nineteen.Columns
