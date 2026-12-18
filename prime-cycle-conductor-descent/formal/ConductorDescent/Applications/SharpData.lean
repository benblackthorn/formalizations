module

public import ConductorDescent.Applications.SlotBins
public import ConductorDescent.Applications.RowDilation
public import ConductorDescent.Applications.BlockWeight
public import ConductorDescent.Applications.ParitySlots

/-!
# A finite system at order 125

Each row is represented by five slot labels modulo 25, with
multiplicities, and a residue modulo five for each imbalance.
The system uses only integer data.
-/

public section

namespace ConductorDescent.SharpData

/-- Occupied labels in a list of slots. -/
@[expose]
def support (u : Fin 5 → Fin 25) : Finset (Fin 25) := Finset.univ.image u

/-- Number of slots at a label. -/
@[expose]
def count (u : Fin 5 → Fin 25) (i : Fin 25) : ℕ :=
  (Finset.univ.filter fun j => u j = i).card

/-- Number of physical sites in a label. -/
@[expose]
def mass (u : Fin 5 → Fin 25) (i : Fin 25) : ℕ :=
  5 * count u i - if i = 0 then 1 else 0

/-- Number of slots in a nonidentity class up to inversion. -/
@[expose]
def signedCount (u v : Fin 5 → Fin 25) (i : Fin 25) : ℕ :=
  count u i + count v i + (count u (-i) + count v (-i))

/-- The total energy contributed by a row. -/
@[expose]
def weight (u : Fin 5 → Fin 25) (f : Fin 25 → Fin 5) : ℤ :=
  ∑ i ∈ support u, blockWeight (mass u i) (f i).val

/-- Sum of products of imbalance residues over occupied starting labels. -/
@[expose]
def correlation (u : Fin 5 → Fin 25) (f : Fin 25 → Fin 5) (d : Fin 25) : ℤ :=
  ∑ i ∈ support u, ((f (d + i)).val : ℤ) * (f i).val

/-- Read one oriented entry. -/
@[expose]
def entry {α : Type*} (f g : Fin 25 → α) (q : Slot) (i : Fin 25) : α :=
  (if q.1 then f else g) (if q.2 then i else -i)

/-- The support, incidence and dilation tests. -/
@[expose]
def Pattern (u v : Fin 5 → Fin 25) : Prop :=
  count u 0 = 1 ∧ count v 0 = 1 ∧ 1 ∈ support u ∪ support v ∧
  (∀ d ∈ support u ∪ support v, d ≠ 0 → signedCount u v d = 2) ∧
  (∀ d, d ≠ 0 → slotBin u d + slotBin v d ≠ 1) ∧
  ¬ Dilation.RowLift 25 ((support u).image Fin.val) ((support v).image Fin.val)

/-- The order-two tests in terms of the finite label data. -/
@[expose]
def Parity (u v : Fin 5 → Fin 25) (f g : Fin 25 → Fin 5) : Prop :=
  (∀ i, i ∉ support u → f i = 0) ∧ (∀ i, i ∉ support v → g i = 0) ∧
  (5 : ℤ) ∣ (∑ i ∈ support u, ((f i).val : ℤ)) ∧
  (5 : ℤ) ∣ (∑ i ∈ support v, ((g i).val : ℤ)) ∧
  weight u f + weight v g = 200 ∧
  (∀ d, d ≠ 0 → (5 : ℤ) ∣ correlation u f d + correlation v g d) ∧
  (∀ d ∈ support u ∪ support v, d ≠ 0 → ∀ q r,
    entry (count u) (count v) q d = 1 → entry (count u) (count v) r d = 1 →
    entry f g q d = entry f g r d ∨ entry f g q d = -entry f g r d)

end ConductorDescent.SharpData
