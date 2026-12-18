module

public import ConductorDescent.Census24.PageProposal
public import ConductorDescent.Census24.Menus

/-!
# Addresses of the initial records

Concatenating the pages gives a single interval of addresses.
A binary subdivision finds a page without searching all earlier
pages. Both menus at the first step use this same directory.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- An address space with its record reader. -/
structure Reader where
  /-- Number of records in the address space. -/
  size : ℕ
  /-- Value stored at the given address. -/
  read : ℕ → ℕ

/-- Concatenate two address spaces. -/
@[expose]
def join (a b : Reader) : Reader :=
  ⟨Nat.add a.size b.size,
    fun i => if Nat.blt i a.size then a.read i else b.read (Nat.sub i a.size)⟩

/-- Index the first 2^n pages, filling unused leaves with empty pages. -/
@[expose]
def directory (ps : List Page) : ℕ → Reader
  | 0 =>
    let p := ps.headD (0,[])
    ⟨p.1,fetch 180 (decode p.2)⟩
  | n+1 => join (directory ps n) (directory (ps.drop (2^n)) n)

/-- The common menu for both rows. -/
@[expose]
def initialMenu : Menu :=
  let d := directory initialPages 8
  ⟨d.size,fun i => fetch 20 (d.read i),fun i => readKey (d.read i)⟩

private theorem address_page (ps : List Page) (n : ℕ) {j : ℕ}
    (hj : j < ps.length) (hs : j < 2^n) {i : ℕ} (hi : i < ps[j].1) :
    ∃ k < (directory ps n).size,
      (directory ps n).read k = fetch 180 (decode ps[j].2) i := by
  induction n generalizing j ps with
  | zero =>
    have h : j = 0 := by rw [pow_zero] at hs; omega
    subst j
    cases ps with
    | nil => simp at hj
    | cons p ps => exact ⟨i,hi,rfl⟩
  | succ n ih =>
    let l := directory ps n
    let r := directory (ps.drop (2^n)) n
    change ∃ k < l.size + r.size, (join l r).read k = _
    rcases lt_or_ge j (2^n) with h | h
    · obtain ⟨k,hk,he⟩ := ih ps hj h hi
      change k < l.size at hk
      refine ⟨k,by omega,?_⟩
      simp only [join, Nat.blt_eq, hk, ite_true]
      exact he
    rw [pow_succ] at hs
    have ht : j-2^n < (ps.drop (2^n)).length := by rw [List.length_drop]; omega
    have eq : (ps.drop (2^n))[j-2^n] = ps[j] := by
      simp only [List.getElem_drop, Nat.add_sub_of_le h]
    obtain ⟨k,hk,he⟩ := ih (ps.drop (2^n)) ht (by omega) (by rw [eq]; exact hi)
    rw [eq] at he
    change k < r.size at hk
    refine ⟨l.size+k,by omega,?_⟩
    simp only [join, Nat.blt_eq, ite_eq_right (by omega : ¬l.size+k < l.size),
      Nat.sub_eq, Nat.add_sub_cancel_left]
    exact he

theorem initial_record {w : Word} (hw : Balanced w) (ho : Initial w) :
    ∃ i < initialMenu.size, Reads 3 w (initialMenu.view i) ∧
      initialMenu.key i = (transform 3 false w * transform 3 true w) % modulus 3 := by
  obtain ⟨hx,hy⟩ := opening hw ho
  obtain ⟨p,hp,i,hi,he⟩ := initial_checked _ hx _ hy
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp
  have sz : initialPages.length ≤ 2^8 := by decide +kernel
  obtain ⟨k,hk,ek⟩ := address_page _ 8 hj (hj.trans_le sz) hi
  rw [he, Nat.mod_eq_of_lt (record_lt (three_columns hw))] at ek
  refine ⟨k,hk,?_⟩
  simp only [initialMenu, ek, read_record (three_columns hw)]
  exact ⟨record_columns hw, by rw [← threeSum_eq hw, ← threeSum_eq hw]; rfl⟩

end ConductorDescent.Census24
