module

public import PD3.ExitEquation

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool)

omit [DecidableEq S] in
theorem truncate_cost (h : S → ℝ) (a : ℝ) :
    dissipation c p (fun z => min a (h z)) ≤
      2 * ∑ z, min a (h z) * (h z - transition c p h z) := by
  let u := fun z => min a (h z)
  let v := fun z => h z - u z
  have uv (z) : u z * v z = a * v z := by
    unfold v u
    rcases le_total a (h z) with b | b
    · rw [min_eq_left b]
    simp [min_eq_right b]
  have e : ∑ z, u z * transition c p v z ≤ ∑ z, u z * v z := by
    simp_rw [uv]
    rw [← mul_sum,← doubly c p v,mul_sum]
    apply sum_le_sum
    intro z _
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) ((joint p).nonneg_E
      fun w => sub_nonneg.mpr (min_le_right _ _))
  have t (z) : transition c p v z = transition c p h z - transition c p u z := Law.sub ..
  rw [dissipation_eq]
  change 2 * (∑ z, u z * (u z - transition c p u z)) ≤ 2 * (∑ z, u z * (h z - _))
  simp only [t,v,mul_sub,sum_sub_distrib] at e ⊢
  linarith

variable {c p} {P : Finset S}

theorem hit_dissipation (e : Grounded c p P) (y : S) {a : ℝ} (ha : 0 ≤ a) :
    dissipation c p (fun z => min a (hit c p P y z)) ≤ 2*a := by
  apply (truncate_cost ..).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let h := hit c p P y
  have t (z) : 0 ≤ transition c p h z := (joint p).nonneg_E (fun _ => (hit_mem e y _).1)
  have b (z) : min a (h z) * (h z - transition c p h z) ≤ if z = y then a else 0 := by
    by_cases r : z = y
    · rw [ite_eq_left r]
      exact (mul_le_of_le_one_right (le_min ha (hit_mem e y z).1)
        ((sub_le_self _ (t z)).trans (hit_mem e y z).2)).trans (min_le_left _ _)
    rw [ite_eq_right r]
    by_cases s : z ∈ P
    · have l : h z = 0 := by rw [show h z = _ from hit_pin e y s,ind_false r]
      rw [l,min_eq_right ha,zero_mul]
    exact (by rw [show h z = transition c p h z from hit_free c p y s,sub_self,mul_zero])
  simpa using sum_le_sum (s := univ) (fun z _ => b z)

omit [DecidableEq S] [Fintype S] in
theorem level_propagate {h : S → ℝ} {z : S} (f : h z = transition c p h z)
    (top : ∀ w, 0 < (joint p).mass w → h (c.perm w z) ≤ h z)
    (w : G → Bool) (hw : 0 < (joint p).mass w) : h (c.perm w z) = h z := by
  have d : ∀ v, 0 ≤ (joint p).mass v * (h z - h (c.perm v z)) := by
    intro v
    rcases ((joint p).nonneg v).eq_or_lt with a | a
    · rw [← a,zero_mul]
    exact mul_nonneg a.le (sub_nonneg.mpr (top v a))
  have k : (joint p).E (fun v => h z - h (c.perm v z)) = 0 := by
    rw [Law.sub,Law.const]
    exact sub_eq_zero.mpr f
  exact (sub_eq_zero.mp ((mul_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun v _ => d v).mp k w (mem_univ w))).resolve_left hw.ne')).symm

def highStep (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (h : S → ℝ)
    (a : ℝ) (z u : S) : Prop :=
  z ∉ P ∧ a ≤ h u ∧ ∃ w, 0 < (joint p).mass w ∧ c.perm w z = u

/-- A path to the prescribed exit in the superlevel set. It uses only
genuine steps before the next pin, including after partial exposure. -/
theorem hit_path (e : Grounded c p P) {y z : S} {a : ℝ}
    (ha : 0 < a) (hz : a ≤ hit c p P y z) :
    Relation.ReflTransGen (highStep c p P (hit c p P y) a) z y := by
  let h := hit c p P y
  let R := Relation.ReflTransGen (highStep c p P h a) z
  let U := univ.filter R
  have r : z ∈ U := mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩
  obtain ⟨x,hx,m⟩ := exists_max_image U h ⟨z,r⟩
  have l := hz.trans (m _ r)
  have final' (t : S) (ht : t ∈ U) (et : h t = h x) (pt : t ∈ P) : R y := by
    have q : t = y := by
      by_contra n
      have g := hit_pin e y pt
      rw [ind_false n] at g
      exact (ha.trans_le l).ne' (et.symm.trans g)
    exact q ▸ (mem_filter.mp ht).2
  obtain ⟨v,vp,vc⟩ := e.exists_clear
  let W := U.filter fun t => h t = h x
  obtain ⟨u,hu,d⟩ := exists_min_image W (lag (c.perm v) P) ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨uU,eu⟩ := mem_filter.mp hu
  by_cases b : u ∈ P
  · exact final' u uU eu b
  have step (w) (hw : 0 < (joint p).mass w) (p' : a ≤ h (c.perm w u)) : c.perm w u ∈ U :=
    mem_filter.mpr ⟨mem_univ _,((mem_filter.mp uU).2).tail ⟨b,p',w,hw,rfl⟩⟩
  have k : h (c.perm v u) = h u := by
    refine level_propagate (c := c) (p := p) (hit_free c p y b) ?_ v vp
    intro w hw
    change h (c.perm w u) ≤ h u
    rw [eu]
    rcases le_total (h (c.perm w u)) a with q|q
    · exact q.trans l
    exact m _ (step w hw q)
  have g := k.trans eu
  have a' := step v vp (l.trans g.ge)
  by_cases f : c.perm v u ∈ P
  · exact final' _ a' g f
  have ds := d _ (mem_filter.mpr ⟨a',g⟩)
  have dr := lag_succ (vc u) f
  omega

end Current

end PD3
