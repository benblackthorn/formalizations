module

public import ConductorDescent.Applications.ColumnBank
public import ConductorDescent.Applications.DigitPlanes

/-!
# Short linear combinations of the sign equations

The row reduction proposes one linear combination per system.
The candidate is packed in three planes of thirty coefficients,
with the low plane marking nonzero entries. A separate kernel
check of the combination is required at every position.
-/

public section

namespace ConductorDescent.SparseRows

open DigitCheck

/-- The thirty weights proposed for each system. -/
@[expose]
def readColumn (c : List (List Nat)) (i : ℕ) :=
  (⟨ColumnBank.column c i, ColumnBank.column c (i + 30), ColumnBank.column c (i + 60)⟩ : Lanes)

/-- Search for a combination of rows with one, two or three nonzero entries
whose scalar product with any vector of signs is nonzero. -/
@[expose]
def offer (parts : List (List Nat)) (a w n k positive : Nat) : Nat := Id.run do
  -- The eleven systems with empty intersection need no restoration.
  if k == 0 then
    return 0x7f6edfdd5feffef7ffb7afadafeffffd1e9f7f7effe7f6fbffffeff3f6dfffff |||
      (0xc8c5a50dfe8a5d595a50e08b01823ae2d0e59b096d05aeddff40018fbff6fffa <<< 256) |||
      (0x1247ef8b3fe9151c301ee71ccef835a5cc8ea851c1797526190b1cd49e7a5a18 <<< 512) |||
      (0xf4e678b2f2cb05f9a23284bec2dbcc429b654f1d9cc143808bf575c <<< 768)
  -- Packed field operations on the three bit planes.
  let bits := fun j => 2 ^ j - 1
  let choose := fun (t x y : Nat) => y ^^^ (t &&& (x ^^^ y))
  let zero := ((0, 0, 0) : Nat × Nat × Nat)
  let select := fun t (x y : Nat × Nat × Nat) =>
    (choose t x.1 y.1, choose t x.2.1 y.2.1, choose t x.2.2 y.2.2)
  let prod := fun (x y : Nat × Nat × Nat) =>
    (x.1 &&& y.1, x.2.1 ^^^ y.2.1, x.2.2 ^^^ y.2.2 ^^^ (x.2.1 &&& y.2.1))
  let inv := fun (x : Nat × Nat × Nat) => (x.1, x.2.1, x.2.2 ^^^ x.2.1)
  let diff := fun (x y : Nat × Nat × Nat) =>
    let b := x.1 &&& y.1
    let d := x.2.1 ^^^ y.2.1
    let e := x.2.2 ^^^ y.2.2
    let z := (x.1 ^^^ y.1) ||| (b &&& (d ||| e))
    let m := choose b (choose d e (x.1 ^^^ x.2.1)) (choose x.1 x.2.1 y.2.1)
    let h := choose (x.2.1 &&& d) y.2.2 (x.2.2 ^^^ y.2.1)
    (z, m, choose b h (choose x.1 x.2.2 (y.1 ^^^ y.2.2)))
  let plus := fun x (y : Nat × Nat × Nat) => diff x (y.1, y.2.1, y.1 ^^^ y.2.2)
  let mut bank := #[]
  for group in parts do
    let mut x := 0
    for z in group.reverse do x := (x <<< 4096) ||| z
    bank := bank.push x
  let cut := fun h j => bank.getD (h + j) 0 >>> a &&& bits w
  -- Restore the prescribed number of common sites in increasing mask order.
  let mut weights := #[0]
  let mut G := Array.replicate n 0
  let mut length := 0
  for i in [:2^n] do
    if i > 0 then weights := weights.push (weights.getD (i/2) 0 + i%2)
    if weights.getD i 0 != k then continue
    -- Six requests every placement. A smaller value prescribes the
    -- number of common sites in the first half of the free sites.
    if positive < 6 && weights.getD (i % 2^(n/2)) 0 != positive then continue
    let mask := bits w <<< (length*w)
    for j in [:n] do
      if i.testBit j then G := G.setIfInBounds j (G.getD j 0 ||| mask)
    length := length + 1
  let q := w * length
  let low := bits q
  let expand := fun i => i * (low / bits w)
  let tile := fun d x => Id.run do
    let mut y := x &&& low
    for i in [:d] do y := y ||| (y <<< (q*2^i))
    return y
  let mut counts := Array.replicate (n + 1) 0
  counts := counts.setIfInBounds 0 (bits w)
  let mut A := #[]
  let mut X := #[]
  let mut Z := #[]
  let mut left := #[]
  let mut right := #[]
  for i in [:29] do
    let h := bits w ^^^ (cut 58 i ||| cut 29 i ||| cut 0 i)
    let mut g := 0
    let mut active := 0
    for j in [:n+1] do
      let old := counts.getD j 0
      g := g ||| (expand (old &&& h) &&& G.getD j 0)
      counts := counts.setIfInBounds j (choose h active old)
      active := old
    let aa := expand (cut 58 i)
    let xx := expand (cut 0 i) ||| g
    let zz := expand (cut 29 i) ||| g
    A := A.push aa
    X := X.push xx
    Z := Z.push zz
    left := left.push (tile 4 (low ^^^ (aa ||| xx)) &&& bits (q*9))
    right := right.push (tile 5 (low ^^^ (aa ||| zz)) &&& bits (q*19))
  let aa := fun i => A.getD i 0
  let xx := fun i => X.getD i 0
  let zz := fun i => Z.getD i 0
  -- The directed equations followed by the two total masses.
  let mut rows := #[]
  for t in [1:29] do
    let mut l1 := 0
    let mut l2 := 0
    let mut r1 := 0
    let mut r2 := 0
    let mut score := zero
    for i in [:29] do
      let j := (i+29-t)%29
      let f := (i+t)%29
      let rl := right.getD i 0
      let ll := left.getD i 0
      l1 := choose ll ((l1 <<< q) ||| aa j) l1
      l2 := choose ll ((l2 <<< q) ||| xx f) l2
      r1 := choose rl ((r1 <<< q) ||| zz j) r1
      r2 := choose rl ((r2 <<< q) ||| aa f) r2
      score := diff score (aa i &&& aa f, low, 0)
      score := diff score (xx i &&& xx f, 0, 0)
      score := diff score (zz i &&& zz f, 0, 0)
    let nz := (r1 ^^^ r2) ||| ((l1 ^^^ l2) <<< (q*19)) ||| (score.1 <<< (q*28))
    let neg := r2 ||| (l2 <<< (q*19)) ||| (score.2.2 <<< (q*28))
    rows := rows.push (nz, score.2.1 <<< (q*28), neg)
  rows := rows.push (bits (q*10) <<< (q*19), 0, 0)
  let b := low <<< (q*28)
  rows := rows.push (bits (q*19) ||| b, 0, b)
  for i in [:30] do
    let c := rows.getD i zero
    rows := rows.setIfInBounds i (c.1 ||| (low <<< (q*(29+i))), c.2)
  let ext := fun x => tile 6 x &&& bits (59*q)
  let dup := fun (x : Nat × Nat × Nat) => (ext x.1, ext x.2.1, ext x.2.2)
  let get := fun j (x : Nat × Nat × Nat) =>
    (x.1 >>> (j*q), x.2.1 >>> (j*q), x.2.2 >>> (j*q))
  -- Reduce all the systems at once, keeping the row transformations.
  let mut lock := Array.replicate 30 0
  for j in [:29] do
    let mut chosen := zero
    let mut taken := 0
    let mut selected := #[]
    for i in [:30] do
      let c := rows.getD i zero
      let e := (c.1 >>> (q*j)) &&& ((lock.getD i 0 ||| taken) ^^^ low)
      let h := ext e
      selected := selected.push h
      chosen := select h c chosen
      lock := lock.setIfInBounds i (lock.getD i 0 ||| e)
      taken := taken ||| e
    let scale := prod (dup (inv (get j chosen))) chosen
    for i in [:30] do
      let c := rows.getD i zero
      let row := diff c (prod (dup (get j c)) scale)
      rows := rows.setIfInBounds i (select (selected.getD i 0) scale row)
  -- Short linear combinations incompatible with signs.
  let reject := fun q low (v : Nat × Nat × Nat) => Id.run do
    let mut one := 0
    let mut two := 0
    let mut extra := 0
    let mut lo := 0
    let mut hi := 0
    for j in [:29] do
      let u := (v.1 >>> (q*j)) &&& low
      let m := (v.2.1 >>> (q*j)) &&& u
      hi := hi ||| m
      lo := lo ||| (u ^^^ m)
      extra := extra ||| (u &&& one &&& two)
      two := two ^^^ (u &&& one)
      one := one ^^^ u
    let mix := lo &&& hi
    let bad := (one &&& (low ^^^ mix)) ||| (two &&& mix &&& (low ^^^ one))
    return bad &&& (low ^^^ extra)
  let mut out := zero
  let mut remaining := low
  for v in rows do
    let use := reject q low v
    remaining := remaining &&& (low ^^^ use)
    out := select (ext use) (get 29 v) out
  -- In exceptional systems also inspect sums of two or three rows.
  if remaining != 0 then
    for p in [:q] do
      if !remaining.testBit p then continue
      let project := fun z => Id.run do
        let mut s := 0
        for j in [:59] do
          if Nat.testBit z (j*q+p) then s := s ||| 2^j
        return s
      let mut localRows := #[]
      for r in rows do
        localRows := localRows.push (project r.1, project r.2.1, project r.2.2)
      let mut witness := zero
      for i in [:30] do
        if witness.1 != 0 then break
        for j in [:i] do
          if witness.1 != 0 then break
          let u := localRows.getD i zero
          let v := localRows.getD j zero
          for r in [plus u v, diff u v, plus u (plus v v), diff u (plus v v)] do
            if reject 1 1 r != 0 then
              witness := r
              break
            for h in [:j] do
              let y := localRows.getD h zero
              for z in [plus r y, diff r y] do
                if reject 1 1 z != 0 then
                  witness := z
                  break
              if witness.1 != 0 then break
            if witness.1 != 0 then break
      let spread := fun z => Id.run do
        let mut s := 0
        for j in [:30] do
          if Nat.testBit z (j+29) then s := s ||| 2^(j*q+p)
        return s
      let y := (spread witness.1, spread witness.2.1, spread witness.2.2)
      out := select (ext (2^p)) y out
  return out.1 ||| (out.2.1 <<< (q*30)) ||| (out.2.2 <<< (q*60))

end ConductorDescent.SparseRows
