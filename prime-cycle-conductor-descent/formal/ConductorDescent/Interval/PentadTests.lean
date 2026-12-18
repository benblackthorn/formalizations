module

public import ConductorDescent.Interval.PentadRows

/-!
# Weighted tests at a lift of either quotient lag

A weight on differences may be bounded by assigning prices to
the source and target labels. For each of the four halves we can
choose the cheapest available pair of price lists.
-/

public section

namespace ConductorDescent.Interval.Pentad

/-- Price of all source and target labels. -/
@[expose]
def fee (q : Pair) (x y : Row) : ℕ := q.1.dot x + q.2.dot y

/-- A weight and some price lists for it. -/
structure Cover where
  /-- Weights on label differences to be covered by the endpoint prices. -/
  weight : Row
  /-- Initial pair of source and target price lists in the minimum cost calculation. -/
  first : Pair
  /-- Alternative pairs of price lists for the same weights. -/
  rest : List Pair

/-- Every source and target must pay at least the weight of their difference. -/
@[expose]
def Covers (w : Row) (p : Pair) : Prop :=
  ∀ i j : Fin 5, w.get (i-j) ≤ p.1.get i + p.2.get j

/-- Verify a complete list of prices for a given weight. -/
@[expose]
def verified (c : Cover) : Bool :=
  (c.first :: c.rest).all fun p => decide (∀ i j : Fin 5,
    c.weight.get (i-j) ≤ p.1.get i + p.2.get j)

/-- Cheapest price for one bijection. -/
@[expose]
def best (c : Cover) (x y : Row) : ℕ :=
  c.rest.foldr (fun p n => min (fee p x y) n) (fee c.first x y)

/-- The four bijections at a lift of a quotient lag. -/
@[expose]
def price (c : Cover) (x y : Pair) (out : Bool) : ℕ :=
  let u := if out then x.swap else x
  let v := if out then y.swap else y
  best c x.1 u.1 + best c x.2 u.2 + best c y.1 v.1 + best c y.2 v.2

/-- The changes allowed by the individual capacities and all the weights. -/
@[expose]
def possible (x y : Pair) (out : Bool) (cs : List Cover) : List Row :=
  options.filter fun h =>
    h.below (cap x y out) && cs.all fun c => decide (c.weight.dot h ≤ price c x y out)

/-- Require a bracketing pair for each average. Inside the odd-order subgroup,
symmetric columns alone can give only even totals. -/
@[expose]
def plausible (z : Row) (out : Bool) (hs : List Row) : Bool :=
  let m := if out then 9 else 8
  (out || (z.b % 2 == 0 && z.c % 2 == 0) || hs.any fun r => !r.symmetric) &&
    (hs.any fun r => decide (m*r.a ≤ z.a)) && (hs.any fun r => decide (z.a ≤ m*r.a)) &&
    (hs.any fun r => decide (m*r.b ≤ z.b)) && (hs.any fun r => decide (z.b ≤ m*r.b)) &&
    (hs.any fun r => decide (m*r.c ≤ z.c)) && (hs.any fun r => decide (z.c ≤ m*r.c)) &&
    (hs.any fun r => decide (m*r.d ≤ z.d)) && (hs.any fun r => decide (z.d ≤ m*r.d)) &&
    (hs.any fun r => decide (m*r.e ≤ z.e)) && (hs.any fun r => decide (z.e ≤ m*r.e))

/-- Apply a list of weights to the two rows. -/
@[expose]
def check (x y : Pair) (cs : List Cover) : Bool :=
  plausible (total x y false) false (possible x y false cs) &&
  plausible (total x y true) true (possible x y true cs)

/-- Test the totals over the subgroup at differences zero, one and two. -/
@[expose]
def congruent (x y : Pair) : Bool :=
  let z := total x y false
  z.a % 7 == 0 && z.b % 7 == 2 && z.c % 7 == 2

/-- No zero label on either row and no agreement outside the subgroup. -/
@[expose]
def exceptional (x y : Pair) : Bool :=
  x.1.a + x.2.a + y.1.a + y.2.a == 0 && (total x y true).a == 0

end ConductorDescent.Interval.Pentad
