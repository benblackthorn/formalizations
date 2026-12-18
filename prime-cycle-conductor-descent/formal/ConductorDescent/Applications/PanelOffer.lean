module

public import ConductorDescent.Applications.PanelPairs

/-!
# Proposing the surviving comparisons

For each key use one list for each orientation. Delete a
code if every report with the opposite orientation fails
the inventory tests against it. The checks on the two lists
will use the original reported codes throughout.
-/

public section

namespace ConductorDescent.Pentagon.Panels

/-- Suggest two sides of each remaining comparison. -/
@[expose]
def offer (xs : List ℕ) : List Group :=
  let cell := fun (x d : ℕ) => (x >>> (3*d)) &&& 7
  let data := fun (x : ℕ) =>
    let a := (List.range 25).foldl (fun s d => s + (cell x d <<< (8*d))) 0
    let b := (List.range 25).foldl (fun s d => s + (cell x d <<< (8*((25-d)%25)))) 0
    let r := 2*((a*b)%(2^200-1)) + a + b - 12
    let diff := fun (i j : ℕ) => (16+((r >>> (8*i)) &&& 15)-((r >>> (8*j)) &&& 15)) &&& 15
    let ids := [(10,0),(5,0),(12,2),(6,1),(3,12),(11,6),(7,3),(9,11),
        (8,7),(4,9),(2,8),(1,4)]
    let k := ids.foldl (fun t p => t*16+diff p.1 p.2) 0
    let l := ids.foldl (fun t p => t*16+diff p.2 p.1) 0
    let n := fun d => cell x d + cell x (25+d)
    let u := n 1
    let v := n 2
    let w := n 3
    let z := n 4
    let first := (u+v)*w+v*z != 0
    let second := (u+w)*z+u*v != 0
    (x,k,l,u+z,v+w,first,second)
  let tags := xs.map data
  let active := tags.filter fun (_,k,l,u,v,s,t) =>
    tags.any fun (_,a,b,c,d,p,q) =>
      k == b && l == a && u+c != 1 && v+d != 1 && (s || p) && (t || q)
  let heads := (active.map (fun (_,k,l,_) => min k l)).eraseDups
  heads.map fun key =>
    let left := active.filterMap fun (x,k,_,_) => if k == key then some x else none
    let right := active.filterMap fun (x,_,l,_) => if l == key then some x else none
    (left,right)

end ConductorDescent.Pentagon.Panels
