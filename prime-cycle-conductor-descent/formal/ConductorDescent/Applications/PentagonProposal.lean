module

public import ConductorDescent.Applications.PentagonCheck

/-!
# Proposed comparison banks and reports

After sorting, mark the groups consisting of plain words, and
suggest the positions of every group to be retained. Transpose
the code bits in small squares and store each column in base
two to the 4096. No proof relies on how the proposal was made.
-/

public section

namespace ConductorDescent.Pentagon.Check

/-- Propose initial records for all sorted free labels. -/
@[expose]
def opening (q : ℕ) : List ℕ := Id.run do
  let mut parents := []
  for a in [:q] do
    for b in [a:q] do
      for c in [b:q] do
        for d in [c:q] do
          let mut row := if d == 0 then 0 else 1 <<< (3*(5*q))
          for i in [:5*q] do
            let value := [0,a,b,c,d].count (i%q) - if i == 0 then 1 else 0
            row := row + (value <<< (3*i))
          parents := row :: parents
  return parents.reverse

/-- The report, the proposed code bank and its positions. -/
@[expose]
def proposal (q k p time letter places past : ℕ) (turn : Bool)
    (parents : List ℕ) (lo hi : ℕ) : ℕ × List ℕ × Offer :=
  -- In the first comparison, the smaller leading digit cannot exceed (p+50)/2.
  if past = 0 ∧ p+50 < 2*(lo >>> (3*places)) then (0,[],[],[],[]) else Id.run do
    let cell := fun x i : ℕ => (x >>> (3*i)) &&& 7
    let piece := fun x a n : ℕ => (x >>> a) &&& (2^n-1)
    let span := k*(5*q)*3
    -- Four weights and their inverses in separate fields.
    let mut table := #[]
    for i in [:k*(5*q)] do
      let j := i/(5*q)
      let d := i%(5*q)
      let t := time ^ j
      let u := time ^ ((2*k-j)%(2*k))
      let mut value := 0
      for h in [:4] do
        let a := (2*h)*(places+6)
        let f := t * letter ^ ((h+1)*d) % p
        let g := u * letter ^ ((h+1)*((5*q-d)%(5*q))) % p
        value := value + (f <<< a) + (g <<< (a+places+6))
      table := table.push value
    -- All proposed first-child layouts for one time column.
    let splits := fun (r j : ℕ) => Id.run do
      let size := 12/k
      let beginAt := j*(5*q)
      let mut target := if k == 4 then 0 else 32*size
      let mut room := 2*size
      let mut work := #[0]
      let mut digits := #[]
      for d in [:(5*q)] do
        let i := beginAt+d
        let cap := cell r i
        if cap == 0 then continue
        digits := digits.push d
        -- At resolution eight compare the two children. Otherwise
        -- compare colours one and four, then two and three.
        let a := d%5
        if k == 4 then
          if a == 0 then target := target + 16*cap
          if a == 1 then target := target + cap
        let mark := if !turn then 0 else
          if k == 4 then (if a == 0 then 32 else if a == 1 || a == 4 then 1 else 0)
          else if a == 0 then 32 else if a == 1 then 33 else
            if a == 2 then 64 else if a == 3 then 0 else 31
        let unit := 1 + 32*mark + (1 <<< (16+3*d))
        room := room-cap
        let mut next := #[]
        for x in work do
          let need := size-(x &&& 31)
          let top := min need cap
          for c in [need-room:top+1] do
            next := next.push (x+c*unit)
        work := next
      let mut out := #[]
      for x in work do
        if turn && ((x >>> 5) &&& 2047) != target then continue
        let layout := x >>> 16
        let mut v := 0
        for d in digits do
          v := v + (cell layout d)*(table.getD (beginAt+d) 0)
        out := out.push (layout <<< (3*beginAt),2*v)
      return out
    let lane := places+6
    let mask := 2^lane-1
    let stride := 4*places
    let field := 2^span-1
    let spread := p*((2^(8*lane)-1)/mask)
    -- Gather signed keys over all parents meeting this window.
    let mut words := #[]
    let mut ids := []
    let mut parent := 0
    for r in parents do
      let index := parent
      parent := parent+1
      let previous := piece r span past <<< stride
      let opposite := piece r (span+past) past <<< stride
      let floor := min previous opposite
      if floor ≥ hi || floor + 2^stride ≤ lo then continue
      let size := words.size
      let old := r &&& field
      let active := piece r (span+past+past) 1
      let mut base := 0
      for i in [:(k*(5*q))] do
        base := base + cell r i * (spread-table.getD i 0)
      let mut partials := #[(0,base)]
      for j in [:k] do
        let parts := splits r j
        if parts.isEmpty then break
        let mut more := #[]
        for (a,u) in partials do
          for (d,v) in parts do
            let layout := a+d
            let terms := u+v
            if j+1 < k then
              more := more.push (layout,terms)
            else
              if 2*layout > old then continue
              let mut x := previous
              let mut y := opposite
              for h in [:4] do
                let t := terms >>> (2*h*lane)
                let score := ((t &&& mask)*((t >>> lane) &&& mask))%p
                x := x + (score <<< (h*places))
                y := y + (((p+50-score)%p) <<< (h*places))
              let key := min x y
              if key < lo || key ≥ hi then continue
              let tag := 2*key + if x > y then 1 else 0
              let code := layout + (index <<< span)
              let flags := active + if x == y then 2 else 0
              words := words.push ((((tag <<< (span+16)) + code) <<< 2) + flags)
        partials := more
      if size < words.size then ids := index :: ids
    let order := words.qsort
    ids := ids.reverse
    -- Test both orientations and propose all reports in each mixed group.
    let length := span + 16
    let bits := 4*places + past
    let mask := 2^length-1
    let mut rows := #[]
    let mut xs := []
    let mut positions := []
    for i in [:order.size] do
      if i < rows.size then continue
      let key := order.getD i 0 >>> (length+3)
      let mut plain := true
      let mut up := false
      let mut down := false
      let mut stop := i
      for j in [i:order.size] do
        let word := order.getD j 0
        if word >>> (length+3) != key then break
        if word.testBit 0 then plain := false
        if word.testBit 1 || word.testBit (length+2) then up := true
        if !word.testBit (length+2) then down := true
        stop := j+1
      for j in [i:stop] do
        let x := (order.getD j 0 >>> 2) &&& mask
        rows := rows.push (if plain then x + 2^length else x)
        if !plain && up && down then
          let old := parents.getD (x >>> span) 0
          let part := x % 2^span
          let both := part + ((old % 2^span - part) <<< span)
          let mut opp := 0
          for h in [:bits/places] do
            let u := (key >>> (h*places)) % 2^places
            opp := opp + (((p+50-u)%p) <<< (h*places))
          let word := order.getD j 0
          let front := if word.testBit (length+2) then opp else key
          let back := if word.testBit (length+2) then key else opp
          let report := front + ((back + ((word%2) <<< bits)) <<< bits)
          xs := (both + (report <<< (2*span))) :: xs
          positions := j :: positions
    -- Transpose the rows in 64 by 64 squares.
    let transpose := fun (rows : Array ℕ) (n : ℕ) => Id.run do
      let square := 2^4096-1
      let strip := 2^64-1
      let mut swaps := #[]
      for s in [1,2,4,8,16,32] do
        let mask := (square/(2^(64*s)+1)) &&& ((square/(2^s+1)) <<< s)
        swaps := swaps.push (63*s,mask)
      let mut out := []
      for block in [:(n+63)/64] do
        let mut panels := #[]
        for j in [:(rows.size+63)/64] do
          let mut x := 0
          for i in [:64] do
            let a := (rows.getD (64*j+i) 0 >>> (64*block)) &&& strip
            x := x ||| (a <<< (64*i))
          for (s,m) in swaps do
            let change := (x ^^^ (x >>> s)) &&& m
            x := x ^^^ change ^^^ (change <<< s)
          panels := panels.push x
        for j in [:min 64 (n-64*block)] do
          let mut data := 0
          let mut digits := []
          for i in [:panels.size] do
            let x := (panels.getD i 0 >>> (64*j)) &&& strip
            data := data ||| (x <<< (64*(i%64)))
            if (i+1)%64 == 0 then
              digits := data :: digits
              data := 0
          if panels.size%64 != 0 then digits := data :: digits
          out := digits.reverse :: out
      return out.reverse
    return (rows.size,xs.reverse,transpose rows (length+1),ids,positions.reverse)

end ConductorDescent.Pentagon.Check
