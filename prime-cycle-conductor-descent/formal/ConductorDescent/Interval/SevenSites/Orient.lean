module

public import ConductorDescent.Interval.SevenSites.Match

/-!
# Translation and reversal of one row
-/

public section

namespace ConductorDescent.Interval.SevenSites

/-- A change of coordinates which leaves the score unchanged. -/
structure Reading (s : Signs) (u v : Word) : Prop where
  stock_zero : stock base v = 0
  same : score base v = score s u
  size : mass v = mass u
  flat : ∀ r, Flat v r → Flat u r ∨ Flat u (-r)

variable {s : Signs} {u v : Word}

private theorem translated (a : Site) (ha : ∀ i, s (a+i) = base i)
    (h : stock s u = 0) : Reading s u (fun i => u (a+i)) := by
  have sum {R : Type} [AddCommMonoid R] (f : Site → R) :
      seven (fun i => f (a+i)) = seven f := by
    rw [seven_eq, seven_eq]
    exact Equiv.sum_comp (Equiv.addLeft a) f
  have eq (t : Site) : lag base (fun i => u (a+i)) t = lag s u t := by
    unfold lag
    rw [← sum (fun i => weight (s i != s (i+t)) * 16 ^ (u i - u (i+t)).val)]
    simp only [add_assoc,ha]
  constructor
  · unfold stock at h ⊢
    rw [← sum (fun i => weight (s i) * 8 ^ (u i).val)] at h
    simpa only [ha] using h
  · unfold score
    rw [eq,eq,eq]
  · exact sum (fun i => if u i = 0 then 0 else 1)
  intro r hr
  left
  intro i
  simpa only [show a+(i-a)=i by abel] using hr (i-a)

private theorem reversed (a : Site) (ha : ∀ i, s (a-i) = base i)
    (h : stock s (-u) = 0) : Reading s u (fun i => -u (a-i)) := by
  have sum {R : Type} [AddCommMonoid R] (b : Site) (f : Site → R) :
      seven (fun i => f (b-i)) = seven f := by
    rw [seven_eq, seven_eq]
    exact Equiv.sum_comp (Equiv.subLeft b) f
  have eq (t : Site) : lag base (fun i => -u (a-i)) t = lag s u t := by
    unfold lag
    rw [← sum (a-t) (fun i => weight (s i != s (i+t)) * 16 ^ (u i - u (i+t)).val)]
    have e (i : Site) : a-t-i = a-(i+t) := by abel
    have d (i : Site) : a-(i+t)+t = a-i := by abel
    simp only [e,d,ha,neg_sub_neg]
    simp only [bne_comm]
  constructor
  · unfold stock at h ⊢
    rw [← sum a (fun i => weight (s i) * 8 ^ ((-u) i).val)] at h
    simpa only [ha,Pi.neg_apply] using h
  · unfold score
    rw [eq,eq,eq]
  · unfold mass
    simpa only [neg_eq_zero] using sum a (fun i => if u i = 0 then 0 else 1)
  intro r hr
  right
  intro i
  simpa only [sub_sub_cancel,neg_eq_zero,neg_eq_iff_eq_neg,neg_zero] using hr (a-i)

theorem orient (hs : Oriented s) (h : stock s u = 0) (g : stock s (-u) = 0) :
    ∃ v, Reading s u v := by
  rcases hs with ⟨a,ha⟩|⟨a,ha⟩
  · exact ⟨_, translated a ha h⟩
  exact ⟨_, reversed a ha g⟩

theorem raw_match {a b : Signs} (ha : Oriented a) (hb : Oriented b)
    (hu : stock a u = 0) (hu' : stock a (-u) = 0)
    (hv : stock b v = 0) (hv' : stock b (-v) = 0)
    (h : score a u + score b v = 0) : Match u v := by
  obtain ⟨w, hw⟩ := orient ha hu hu'
  obtain ⟨z, hz⟩ := orient hb hv hv'
  obtain ⟨m, r, hr, hj⟩ := matching hw.stock_zero hz.stock_zero (by rw [hw.same,hz.same,h])
  have f : Flat v r ∨ Flat v (-r) := by
    rcases hj with hj|hj
    · exact hz.flat r hj
    simpa only [neg_neg] using (hz.flat (-r) hj).symm
  refine ⟨hw.size.symm.trans (m.trans hz.size), ?_⟩
  rcases hw.flat r hr with hr|hr
  · exact ⟨r,hr,f⟩
  exact ⟨-r,hr,by simpa only [neg_neg] using f.symm⟩

end ConductorDescent.Interval.SevenSites
