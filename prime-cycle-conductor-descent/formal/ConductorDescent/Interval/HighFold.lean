module

public import ConductorDescent.Interval.HighTest

/-!
# Successive bisection for one projected row

Exchanging either pair of quarters or exchanging the two halves
preserves each of the sums used by the high-power test.
-/

public section

namespace ConductorDescent.Interval.High

open ConductorDescent.Interval.Dyadic

private theorem divide (x y : Row) (hx : (∑ i, x.get i) = 4) (hy : (∑ i, y.get i) = 4) :
    ∃ m ∈ (x.plus y).split 4, ∀ f, two f m = two f (x,y) := by
  rcases Row.either x y hx hy with u | u
  · exact ⟨_,u,fun _ => rfl⟩
  exact ⟨_,u,fun _ => add_comm _ _⟩

private theorem quarters {x : Quad}
    (a : (∑ i, x.1.1.get i) = 4) (b : (∑ i, x.1.2.get i) = 4)
    (c : (∑ i, x.2.1.get i) = 4) (d : (∑ i, x.2.2.get i) = 4) :
    ∃ y ∈ refineRow (coarse x), ∀ f, four f y = four f x := by
  obtain ⟨m,u,v⟩ := divide _ _ a b
  obtain ⟨n,s,r⟩ := divide _ _ c d
  exact ⟨(m,n),List.mem_flatMap.mpr ⟨m,u,List.mem_map.mpr ⟨n,s,rfl⟩⟩,
    fun f => congrArg₂ (· + ·) (v f) (r f)⟩

theorem arrange {x : Quad} {i j k : ℕ} (chart : Chart x (i,j,k)) :
    ∃ m ∈ halves i j k, ∃ y ∈ refineRow m, (∀ f, two f m = two f (coarse x)) ∧
      ∀ f, four f y = four f x := by
  have first : (∑ i, (coarse x).1.get i) = 8 := by
    simp only [coarse,Row.get_plus,Finset.sum_add_distrib,chart.one,chart.two]
  have last : (∑ i, (coarse x).2.get i) = 8 := by
    simp only [coarse,Row.get_plus,Finset.sum_add_distrib,chart.three,chart.four]
  have e : (coarse x).1.plus (coarse x).2 = Row.inventory i j k := chart.total
  rw [halves,← e]
  rcases Row.either _ _ first last with v | v
  · obtain ⟨y,h,u⟩ := quarters chart.one chart.two chart.three chart.four
    exact ⟨_,v,y,h,fun _ => rfl,u⟩
  obtain ⟨y,h,u⟩ := quarters (x := x.swap) chart.three chart.four chart.one chart.two
  exact ⟨_,v,y,h,fun _ => add_comm _ _,fun f => (u f).trans (add_comm _ _)⟩

theorem reject {p i j k : ℕ} {x : Quad} (test : check p i j k = true)
    (chart : Chart x (i,j,k)) (h : halfTest p (coarse x) = true)
    (s : fibreTest p x = true) : False := by
  obtain ⟨m,l,y,r,a,b⟩ := arrange chart
  have hm : halfTest p m = true := by simp only [halfTest,a]; exact h
  have hy : fibreTest p y = true := by simp only [fibreTest,b]; exact s
  simp only [check,List.all_eq_true] at test
  have pass := test m l
  simp only [hm,Bool.not_true,Bool.false_or,List.all_eq_true] at pass
  have e := pass y r
  simp [hy] at e

end ConductorDescent.Interval.High
