module

public import RFT41C14SevenMiddle

public section

/- Factor the literal transpose through one even wave per occupied source key plus a single
short-frequency impulse. No rank estimate from one nonzero null vector is used here. -/
open RF.T41.Fourteen.Newton.JZero renaming spin → paritySign
open RF.T41.Fourteen.PhysicalLength renaming Key → G

noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

private theorem key_at (i : ↥U) : key i.val ∈ keys U (bit i.val) := by
  rw [mem_keys,addr_back]
  exact i.property

private theorem either_key (r : Bool) (i : ↥U) :
    key i.val ∈ keys U r ∪ keys U (!r) := by
  have p := key_at i
  by_cases same : bit i.val=r
  · rw [same] at p
    exact Finset.mem_union.mpr (.inl p)
  · rw [(by decide : ∀ a b : Bool, a≠b → a= !b) _ _ same] at p
    exact Finset.mem_union.mpr (.inr p)

private theorem unique_input (k : Bool) {n : I} (s : keys V (!k)={n})
    (i : ↥V) (h : bit i.val ≠ k) : i.val=addr (!k) n := by
  have b := (by decide : ∀ a b : Bool, a≠b → a= !b) _ _ h
  have mem := key_at i
  rw [b,s,Finset.mem_singleton] at mem
  exact (addr_back i.val).symm.trans (by rw [b,mem])

/-- Parity sign on odd columns and unit amplitude on even columns. -/
def amplitude (k : Bool) (j : G) := if bit j then paritySign k else (1:ℂ)

private theorem factor_long (hq : IsPrimitiveRoot q 14) (i j : G)
    (long : bit i=k) :
    phase q i (addr false (key j))*amplitude k j=phase q i j := by
  cases b : bit j
  · have eq : addr false (key j)=j := by simpa only [b] using addr_back j
    rw [amplitude,b,eq]
    simp
  · have eq : twin (addr false (key j))=j := by
      rw [addr_twin]
      change addr true (key j) = j
      simpa only [b] using addr_back j
    have g := phase_twin hq i (addr false (key j))
    rw [eq,long] at g
    rw [amplitude,b,ite_eq_left rfl,mul_comm]
    exact g.symm

private theorem picked {T : Side} (f : ↥T → ℂ) (x : ↥T) (z : ℂ) :
    (∑ j : ↥T, f j*(if j=x then z else 0))=f x*z := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

/-- A pure upper bound for any U, including U with doubled keys.
Both the singleton frequency and its column-majority bit are actual. -/
theorem singleton_upper (hq : IsPrimitiveRoot q 14) (U V : Side)
    (r k : Bool) (one : width V (!k)=1) :
    actual q (U,V) ≤ (keys U r ∪ keys U (!r)).card+1 := by
  obtain ⟨n,s⟩ := singleton (show (keys V (!k)).card=1 by rw [keys_card,one])
  let K := keys U r ∪ keys U (!r)
  let T := glue false K {0}
  let pick : ↥U → ↥T := fun j => ⟨addr false (key j.val),by
    rw [← mem_keys]
    change key j.val ∈ keys (glue false K {0}) false
    rw [glue_bit]
    exact either_key r j⟩
  let last : ↥T := ⟨addr true 0,by simp [T,glue,addr_bit,addr_key]⟩
  have ne (j : ↥U) : pick j ≠ last := by
    intro eq
    have g := congrArg (fun t : ↥T => bit t.val) eq
    change bit (addr false (key j.val))=bit (addr true 0) at g
    rw [addr_bit,addr_bit] at g
    contradiction
  let c := addr (!k) n
  let a := fun j : ↥U => amplitude k j.val
  let b := fun j : ↥U => phase q c j.val - phase q c (pick j).val * a j
  let L : Matrix ↥V ↥T ℂ := Matrix.of fun i t =>
    if t=last then (if bit i.val=k then 0 else 1) else phase q i.val t.val
  let R : Matrix ↥T ↥U ℂ := Matrix.of fun t j =>
    (if t=pick j then a j else 0) + (if t=last then b j else 0)
  have eq : physical q V U=L*R := by
    ext i j
    rw [Matrix.mul_apply]
    change phase q i.val j.val=
      ∑ t : ↥T, L i t*((if t=pick j then a j else 0) + (if t=last then b j else 0))
    simp only [mul_add,Finset.sum_add_distrib,picked]
    have left : L i (pick j)=phase q i.val (pick j).val := ite_eq_right (ne j)
    have right : L i last=(if bit i.val=k then 0 else 1) := by simp [L]
    rw [left,right]
    by_cases h : bit i.val=k
    · rw [ite_eq_left h,zero_mul,add_zero]
      exact (factor_long hq i.val j.val h).symm
    · rw [ite_eq_right h,one_mul,show i.val=c from unique_input k s i h]
      unfold b
      ring
  rw [actual_swap]
  change (physical q V U).rank ≤ K.card+1
  rw [eq]
  have card : Fintype.card ↥T=K.card+1 := by
    rw [Fintype.card_coe]
    exact (glue_sum false K {0}).trans (by rw [Finset.card_singleton])
  rw [← card]
  exact le_trans (Matrix.rank_mul_le_left L R) (Matrix.rank_le_card_width L)

end RF.T41.Fourteen.Rows.Seven
