module

public import ConductorDescent.Census24.Nodes
public import ConductorDescent.Census24.Proposal

/-!
# Bounding a parent by all its matching children

Both words can be oriented independently by translating by zero
or r. Their two menu addresses then occur together in a retained
rectangle, which costs at most four copies of the child fibre.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Group → Rectangle

/-- Retain all pairs in each listed rectangle. -/
@[expose]
def retained (r : ℕ) (m n : Menu) (g : List Rectangle) : List Node :=
  g.flatMap fun p => p.1.flatMap fun i => p.2.map fun j =>
    (store r (m.view i),store r (n.view j))

/-- Children of a node at a binary step. -/
@[expose]
def descendants (r : ℕ) (p : Node) (g : List Rectangle) : List Node :=
  retained (2*r) (binary r (columns p.1)) (binary r (columns p.2)) g

variable {r i j : ℕ} {m n : Menu} {g : List Rectangle} {P : Words} {p : Node}

theorem Complete.includes_equal (h : Complete r m n g) (hp : Valid P)
    (hi : i < m.size) (hj : j < n.size) (ha : Reads r P.1 (m.view i))
    (hb : Reads r P.2 (n.view j)) (he : m.key i = opposite r (n.key j)) :
    P ∈ family r (retained r m n g) := by
  obtain ⟨q,hq,hx,hy⟩ := h i hi j hj he
  apply mem_biUnion.mpr
  refine ⟨(store r (m.view i),store r (n.view j)),List.mem_toFinset.mpr ?_,?_⟩
  · simp only [retained, List.mem_flatMap, List.mem_map]
    exact ⟨q,hq,i,hx,j,hy,rfl⟩
  exact mem_fibre.mpr ⟨hp, ha.stored hp.1, hb.stored hp.2.1⟩

theorem Complete.includes (h : Complete r m n g) (hr : r ∣ 24)
    (hf : Faithful r m) (hg : Faithful r n) (hp : Valid P)
    (hi : i < m.size) (hj : j < n.size) (ha : Reads r P.1 (m.view i))
    (hb : Reads r P.2 (n.view j)) : P ∈ family r (retained r m n g) :=
  h.includes_equal hp hi hj ha hb (matching hr hf hg hp hi hj ha hb)

theorem advance (hr : Step r)
    (h : Complete (2*r) (binary r (columns p.1)) (binary r (columns p.2)) g) :
    (atNode r p).card ≤ 4 * total (2*r) (descendants r p g) := by
  refine le_trans ?_ (Nat.mul_le_mul_left 4 (family_le _ _))
  apply translations (n := 2) (r := r)
  intro P hp
  obtain ⟨hv,ha,hb⟩ := mem_fibre.mp hp
  obtain ⟨x,hx,h₁⟩ := orient hr ha
  obtain ⟨y,hy,h₂⟩ := orient hr hb
  have hw := hv.translate ↑(r*x) ↑(r*y)
  obtain ⟨i,hi,ei⟩ := h₁.address hw.1 hr
  obtain ⟨j,hj,ej⟩ := h₂.address hw.2.1 hr
  exact ⟨x,hx,y,hy,h.includes hr.double (binary_faithful hr _)
    (binary_faithful hr _) hw hi hj ei ej⟩

theorem split_bound (hr : Step r) (q : Report)
    (h : audit (2*r) (binary r (columns p.1)) (binary r (columns p.2)) q.2 q.1 = true)
    {ps : List Node} (he : descendants r p q.2 = ps) {n : ℕ} (ht : total (2*r) ps ≤ n) :
    (atNode r p).card ≤ 4*n := by
  have hb := advance (p := p) hr (verified q h)
  rw [he] at hb
  exact hb.trans (Nat.mul_le_mul_left 4 ht)

end ConductorDescent.Census24
