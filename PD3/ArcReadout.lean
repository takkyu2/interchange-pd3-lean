module

public import PD3.MaxArc
public import PD3.ArcPrice
public import PD3.WindEstimate

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Pulse MarkedCurrent
namespace TraceArc
variable {s a ε : ℝ} {n h r t : ℕ} {ω : Ω}

theorem read_paid (b : 2*a < side n) (z : peak s n 0 ω ≤ a)
    (x : Point 3 n) (t : ℕ) :
    sumTo (physical s n ω) (decode n a) x t = (S s n ω x.val t 0:ℝ)/a := by
  simp only [sumTo,Splice.paid,decoded b z,iterate_physical,← sum_div,← Int.cast_sum,S]
  rw [Finset.sum_apply 0]

theorem actual_time (s : ℝ) (n : ℕ) (ω : Ω) (x : Point 3 n) (t : ℕ) :
    Long (physical s n ω) x (t-1) ↔ t ≤ lastTime n (box s n ω) x.val := by
  rw [long_physical,long_iff (box_inj ..) (box_mem s n ω) x.property,lastTime]
  have v := card_pos.mpr (show (orbitIn (sites 3 n) (box s n ω) x.val).Nonempty
    from ⟨x.val,self_mem _ x.property⟩)
  omega

theorem read_max (p : 0 < a) (b : 2*a < side n) (z : peak s n 0 ω ≤ a) (u : ℝ) :
    Big (physical s n ω) (decode n a) u ↔ u*a < maximum s n 0 ω := by
  constructor
  · rintro ⟨x,t,l,h⟩
    rw [read_paid b z,abs_div,abs_of_pos p,lt_div_iff₀ p] at h
    exact h.trans_le (le_maximum s n 0 ω x.property ((actual_time ..).mp l))
  intro k
  obtain ⟨x,h,t,l,e⟩ := max_eq s n 0 ω
  refine ⟨⟨x,h⟩,t,(actual_time ..).mpr l,?_⟩
  rw [read_paid b z,abs_div,abs_of_pos p,lt_div_iff₀ p,← e]
  exact k

theorem large_cycle (p' : 1 ≤ a) (b : 2*a < side n) (z : peak s n 0 ω ≤ a)
    (u : LargeCycle (physical s n ω) (decode n a) (3*h)) :
    (h:ℝ)^2 ≤ V n * Phi s n ω := by
  have p : 0 < a := by linarith
  obtain ⟨x,t,l,g,j⟩ := u
  have f := (actual_time ..).mp l
  rw [read_paid b z,abs_div,abs_of_pos p,lt_div_iff₀ p] at j
  have h₀ : 0 < t := Nat.pos_of_ne_zero (fun e => by
    rw [e] at j
    simp [S] at j
    exact (not_lt_of_ge (by positivity)) j)
  let C := orbitIn (sites 3 n) (box s n ω) x.val
  have c : C ∈ loops s n ω := mem_image_of_mem _ x.property
  have e : C.card = t := by
    have y : C.card ≤ t := short_card _ _ _ t (fun w =>
      w (t-1) (by omega) (by rw [Nat.sub_add_cancel h₀]; exact (eq_iter ..).mp g))
    exact y.antisymm f
  have k : S s n ω x.val t = D s n ω C := by
    have y := endpoint_lift s n ω x.property
    rw [← e]
    exact y
  rw [k] at j
  have vp := V_pos n
  have h' : (D s n ω C 0:ℝ)^2 ≤ V n * Phi s n ω := by
    rw [← div_le_iff₀' vp]
    exact single_le_sum (f := energy s n ω) (fun _ _ => energy_nonneg ..) c
  exact (sq_le_sq.mpr ((abs_of_nonneg (Nat.cast_nonneg h : 0 ≤ (h:ℝ))).le.trans
    ((show (h:ℝ) ≤ 3*h*a by nlinarith [Nat.cast_nonneg (α := ℝ) h]).trans j.le))).trans h'

end TraceArc

end PD3
