module

public import Order25FifthCharacter

/-! Characterize column shifts by the corresponding equations on row data. -/

public section

namespace Order25.RowIncidence

/-- The field of five elements for fibre labels and exponents. -/
abbrev F := LegendrePairs.Order25.FifthCensus.GapData.F
/-- One permutation of the row labels for each column fibre. -/
abbrev Directions := F → Equiv.Perm F

/-- The entry at row (s,z) and column (k,y) has exponent zk + D(s,k) + yπₖ(s). -/
@[expose]
def exponent (π : Directions) (D : F → F → F) (s z k y : F) : F :=
  z*k + D s k + y * π k s

/-- Subtract the value at zero from the permutation on fibre k. -/
@[expose]
def dir (π : Directions) (k s : F) : F :=
  π k s - π k 0

/-- After subtracting constants the five directions are proportional by nonzero scalars. -/
@[expose]
def Common (π : Directions) : Prop :=
  ∀ k : F, ∃ c : F, c ≠ 0 ∧ ∀ s : F, dir π 0 s = c * dir π k s

/-- A column permutation adds a nonzero row function vanishing at (0,0), up to column phases. -/
@[expose]
def ColumnShift (π : Directions) (D : F → F → F) : Prop :=
  ∃ (σ : Equiv.Perm (F × F)) (m b : F → F → F),
    m 0 0 = 0 ∧ (∃ s z : F, m s z ≠ 0) ∧
      ∀ s z k y : F,
        exponent π D s z (σ (k,y)).1 (σ (k,y)).2 =
          exponent π D s z k y + m s z + b k y

private def col (π : Directions) (D : F → F → F) (s z k y : F) : F :=
  exponent π D s z k y - exponent π D 0 0 k y

private theorem key (π : Directions) (D : F → F → F) (k y : F) :
    col π D 0 1 k y = k := by
  unfold col exponent
  ring

private theorem start_ne (π : Directions) : dir π 0 1 ≠ 0 := by
  intro h
  have he : π 0 1 = π 0 0 := sub_eq_zero.mp h
  exact (by decide : (1 : F) ≠ 0) ((π 0).injective he)

private def Reach (π : Directions) (k : F) : Prop :=
  ∃ c : F, ∀ s : F, dir π 0 s = c * dir π k s

private theorem finish (π : Directions) (h : ∀ k : F, Reach π k) : Common π := by
  intro k
  obtain ⟨c,hc⟩ := h k
  refine ⟨c, ?_, hc⟩
  intro he
  apply start_ne π
  rw [hc 1, he, zero_mul]

private theorem cover : ∀ a k : F, a ≠ 0 →
    k = 0 ∨ k = a ∨ k = a+a ∨ k = (a+a)+a ∨ k = ((a+a)+a)+a := by
  decide

private theorem reciprocal : ∀ b : F, b ≠ 0 → b^3 * b = 1 := by
  decide

private theorem moving (π : Directions) (a : F) (ha : a ≠ 0)
    (line : ∀ k : F, ∃ c : F, ∀ s : F, dir π k s = c * dir π (k+a) s) :
    Common π := by
  have step (k : F) (h : Reach π k) : Reach π (k+a) := by
    obtain ⟨c,hc⟩ := h
    obtain ⟨d,hd⟩ := line k
    refine ⟨c*d, ?_⟩
    intro s
    rw [hc s, hd s, mul_assoc]
  have h0 : Reach π 0 := ⟨1, fun _ => (one_mul _).symm⟩
  have h1 : Reach π a := by simpa only [zero_add] using step 0 h0
  have h2 := step a h1
  have h3 := step (a+a) h2
  have h4 := step ((a+a)+a) h3
  apply finish
  intro k
  rcases cover a k ha with e | e | e | e | e
  · rw [e]; exact h0
  · rw [e]; exact h1
  · rw [e]; exact h2
  · rw [e]; exact h3
  · rw [e]; exact h4

private theorem extract (π : Directions) (D : F → F → F)
    (m u : F → F → F) (a : F) (hw : ∃ s z : F, m s z ≠ 0)
    (aligned : ∀ s z k y : F,
      col π D s z (k+a) (u k y) = col π D s z k y + m s z) :
    Common π := by
  by_cases ha : a = 0
  · have value (k s z : F) : m s z = u k 0 * dir π k s := by
      have hv := aligned s z k 0
      rw [ha, add_zero] at hv
      calc
        m s z = col π D s z k (u k 0) - col π D s z k 0 := by rw [hv]; ring
        _ = u k 0 * dir π k s := by unfold col exponent dir; ring
    obtain ⟨s₀,z₀,h₀⟩ := hw
    have hn : u 0 0 ≠ 0 := by
      intro h
      apply h₀
      rw [value 0 s₀ z₀, h, zero_mul]
    apply finish
    intro k
    refine ⟨(u 0 0)^3 * u k 0, ?_⟩
    intro s
    calc
      dir π 0 s = ((u 0 0)^3 * u 0 0) * dir π 0 s := by
        rw [reciprocal _ hn, one_mul]
      _ = (u 0 0)^3 * (m s 0) := by rw [mul_assoc, value 0 s 0]
      _ = ((u 0 0)^3 * u k 0) * dir π k s := by rw [value k s 0, mul_assoc]
  · apply moving π a ha
    intro k
    refine ⟨u k 1 - u k 0, ?_⟩
    intro s
    calc
      dir π k s = col π D s 0 k 1 - col π D s 0 k 0 := by
        unfold col exponent dir
        ring
      _ = col π D s 0 (k+a) (u k 1) - col π D s 0 (k+a) (u k 0) := by
        rw [aligned s 0 k 1, aligned s 0 k 0]
        ring
      _ = (u k 1 - u k 0) * dir π (k+a) s := by
        unfold col exponent dir
        ring

private def slide (c : F → F) : Equiv.Perm (F × F) where
  toFun p := (p.1, p.2 + c p.1)
  invFun p := (p.1, p.2 - c p.1)
  left_inv := by
    rintro ⟨k,y⟩
    change (k, y + c k - c k) = (k,y)
    rw [add_sub_cancel_right]
  right_inv := by
    rintro ⟨k,y⟩
    change (k, y - c k + c k) = (k,y)
    rw [sub_add_cancel]

theorem columnShift_iff (π : Directions) (D : F → F → F) :
    ColumnShift π D ↔ Common π := by
  constructor
  · rintro ⟨σ,m,b,hzero,hn,h⟩
    have normalized (s z k y : F) :
        col π D s z (σ (k,y)).1 (σ (k,y)).2 = col π D s z k y + m s z := by
      unfold col
      rw [h s z k y, h 0 0 k y, hzero]
      ring
    have first (k y : F) : (σ (k,y)).1 = k + m 0 1 := by
      simpa only [key] using normalized 0 1 k y
    apply extract π D m (fun k y => (σ (k,y)).2) (m 0 1) hn
    intro s z k y
    rw [← first k y]
    exact normalized s z k y
  · intro h
    let c : F → F := fun k => Classical.choose (h k)
    have hc (k s : F) : dir π 0 s = c k * dir π k s :=
      (Classical.choose_spec (h k)).2 s
    refine ⟨slide c, fun s _ => dir π 0 s, fun k _ => c k * π k 0, ?_, ?_, ?_⟩
    · exact sub_self _
    · exact ⟨1,0,start_ne π⟩
    · intro s z k y
      change exponent π D s z k (y + c k) =
        exponent π D s z k y + dir π 0 s + c k * π k 0
      rw [hc k s]
      unfold exponent dir
      ring

end Order25.RowIncidence
