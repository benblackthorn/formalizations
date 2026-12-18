module

public import ConductorDescent.Applications.NativeAudit

/-!
# Proposing representative rows for one window

The proposed zero class has three centred sites. The union of
digits one and four has eight sites and both its moments prescribed.
Complete this choice by two four-site sets. Multiplication of
polynomials packed in base 32 proposes the signed ordering key.

The generator supplies data only. Every nonempty window is checked
on its full columns, without using correctness of this generator.
The empty interval at the end of a level starts the concatenation.
-/

public section

namespace ConductorDescent.Nineteen.Columns

/-- The row planes and their width at a fixed set of addresses. -/
@[expose]
def proposal (l1 l2 start len : Nat) : Nat × Bank :=
  if len = 0 then (0, []) else Id.run do
    -- Tabulate cardinalities and moments in halves of the time interval.
    let full := 2^19 - 1
    let mut counts := #[0]
    let mut sums := #[0]
    let mut squares := #[0]
    let mut powers := #[0]
    let mut opp := #[0]
    let mut mirrors := #[0]
    for i in [1:1024] do
      let y := i / 2
      let u := i % 2
      let n := counts.getD y 0
      let s := sums.getD y 0
      counts := counts.push (n+u)
      sums := sums.push (s+n)
      squares := squares.push (squares.getD y 0+2*s+n)
      powers := powers.push ((powers.getD y 0 <<< 5)+u)
      opp := opp.push ((opp.getD y 0 >>> 5)+(u <<< 90))
      mirrors := mirrors.push ((mirrors.getD y 0 >>> 1)+(u <<< 18))
    let pow := fun x => powers.getD (x &&& 1023) 0 + (powers.getD (x >>> 10) 0 <<< 50)
    let inv := fun x => opp.getD (x &&& 1023) 0 + (opp.getD (x >>> 10) 0 >>> 50)
    -- Partition the four-site sets by sum, the eight-site sets by both moments.
    let mut zeros := #[]
    let mut four : Array (Array Nat) := Array.replicate 19 #[]
    let mut eight : Array (Array Nat) := Array.replicate 361 #[]
    for n in [3,4,8] do
      let mut x := 2^n-1
      for _ in [:75582] do
        if x > full then break
        let lo := x &&& 1023
        let hi := x >>> 10
        let s := sums.getD hi 0
        let c := counts.getD hi 0
        let z := (sums.getD lo 0+s+10*c)%19
        if n == 4 then
          four := four.setIfInBounds z ((four.getD z #[]).push x)
        else
          let q := (squares.getD lo 0+squares.getD hi 0+20*s+100*c)%19
          if n == 8 then
            let j := 19*z+q
            eight := eight.setIfInBounds j ((eight.getD j #[]).push x)
          else if z == 0 then
            let t := mirrors.getD lo 0 + (mirrors.getD hi 0 >>> 10)
            if x ≤ ((t <<< 1) &&& full) + x%2 then zeros := zeros.push (x,q)
        let b := x ^^^ (x &&& (x-1))
        let t := x+b
        x := t ||| (((t ^^^ x)/b) >>> 2)
    -- Each product coefficient occupies five bits. Retain the three low bits.
    let mask := 2^45 - 1
    let ones := mask / 31
    let slots := 7*ones
    let mut arr := #[]
    for g in [start:start+len] do
      let key := if g < 10 then g else g+9
      let e := key/19
      let f := key%19
      for s in [:2] do
        if s == 1 && g == 0 then continue
        let u := if s == 0 then e else (19-e)%19
        let v := if s == 0 then f else (19-f)%19
        for (z,sq) in zeros do
          let z1 := pow z
          let z2 := inv z
          for a in [:19] do
            if (2*sq+2*a*a+l1*l1+l2*l2+u)%19 != 0 then continue
            let b := ((a+19-l1)*10)%19
            let c := ((38-a-l2)*10)%19
            let d := ((38-a+l2)*10)%19
            let h := ((a+l1)*10)%19
            let q' := (3800-v-2*(b*c+c*d+d*h))%19
            for p in eight.getD (19*a+q') #[] do
              if p &&& z != 0 then continue
              let q := full-z-p
              let mut left := #[]
              for x in four.getD b #[] do
                if x &&& p == x then
                  let r := (pow x <<< 190) + (pow (p-x) <<< 760)
                  let t := (inv x <<< 760) + (inv (p-x) <<< 190)
                  left := left.push (x, r+z1, t+z2)
              for y in four.getD c #[] do
                if y &&& q != y then continue
                let r := (pow y <<< 380) + (pow (q-y) <<< 570)
                let t := (inv y <<< 570) + (inv (q-y) <<< 380)
                for (x,l,m) in left do
                  let r0 := (r+l)*(t+m)
                  let w := r0 + (r0 >>> 950)
                  let row := w + (w >>> 95)
                  let k := row &&& mask
                  let j := (row >>> 190) &&& mask
                  let i := (row >>> 760) &&& mask
                  let h1 := ((k &&& slots) <<< 90) + ((j &&& slots) <<< 45) + (i &&& slots)
                  let h2 := (((30*ones-k) &&& slots) <<< 90) +
                    (((24*ones-i) &&& slots) <<< 45) + ((24*ones-j) &&& slots)
                  let code := (x+q-y) + (q <<< 19) + ((p-x) <<< 38)
                  let tag := (min h1 h2)*2 + (if h1 > h2 then 1 else 0)
                  arr := arr.push ((tag <<< 57)+code)
    -- Swap the row and column address bits within 64 by 64 squares.
    let sorted := arr.qsort
    let square := 2^4096 - 1
    let mut swaps := #[]
    for s in [1, 2, 4, 8, 16, 32] do
      let mask := (square / (2^(64*s)+1)) &&& ((square / (2^s+1)) <<< s)
      swaps := swaps.push (63*s,mask)
    let rowMask := 2^57 - 1
    let strip := 2^64 - 1
    let mut panels := #[]
    for j in [:(sorted.size+63)/64] do
      let mut x := 0
      for i in [:64] do
        x := x ||| ((sorted.getD (64*j+i) 0 &&& rowMask) <<< (64*i))
      for (s,m) in swaps do
        let change := (x ^^^ (x >>> s)) &&& m
        x := x ^^^ change ^^^ (change <<< s)
      panels := panels.push x
    -- Write columns little-endian in digits of 4096 bits.
    let mut out := []
    for j in [:57] do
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
    return (sorted.size,out.reverse)

end ConductorDescent.Nineteen.Columns
