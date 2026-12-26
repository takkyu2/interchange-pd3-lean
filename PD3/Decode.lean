module

public import PD3.WeightedCharge
public import PD3.Energy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Two Pulse
namespace MarkedCurrent

variable {s A : ℝ} {n r t : ℕ} {ω : Ω}

def code (n : ℕ) (A : ℝ) (x y : Point 3 n) (z : ℤ) :=
  |(z:ℝ)| ≤ A ∧ (side n:ℤ) ∣ z + x.val 0 - y.val 0

def decode (n : ℕ) (A : ℝ) (x y : Point 3 n) :=
  if z : ∃ z, code n A x y z then ((Classical.choose z:ℤ):ℝ) / A else 0

theorem decode_unit (n : ℕ) (a : 0 < A) (x y : Point 3 n) :
    |decode n A x y| ≤ 1 := by
  unfold decode
  split
  · rename_i h
    rw [abs_div,abs_of_pos a,div_le_iff₀ a,one_mul]
    exact (Classical.choose_spec h).1
  norm_num

theorem code_unique {x y : Point 3 n} (b : 2*A < side n) {i j : ℤ}
    (p : code n A x y i) (q : code n A x y j) : i = j := by
  by_contra h
  have e : (side n:ℤ) ∣ i-j := by
    convert dvd_sub p.2 q.2 using 1
    ring
  have d : (side n:ℝ) ≤ |(i:ℝ)-j| := by
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr h)) ((dvd_abs ..).mpr e)
  linarith only [p.1,q.1,b,d,abs_sub (i:ℝ) j]

theorem decoded (b : 2*A < side n) (z : peak s n 0 ω ≤ A) (x : Point 3 n) :
    decode n A x (physical s n ω x) = (lift s n ω x.val 0:ℝ)/A := by
  have v : code n A x (physical s n ω x) (lift s n ω x.val 0) := by
    refine ⟨(le_peak s n 0 ω x.property).trans z,?_⟩
    rw [value_physical]
    exact word_mod _ _ (history_support s n ω) x.val 0 |>.trans
      (dvd_of_eq (by rw [← box_word]; rfl))
  have u : ∃ i, code n A x (physical s n ω x) i := ⟨_,v⟩
  rw [decode,dite_eq_left u,code_unique b (Classical.choose_spec u) v]

theorem by_cycle (s : ℝ) (n : ℕ) (ω : Ω) (F : Finset Loc → Loc → ℝ) :
    (∑ x ∈ sites 3 n, F (orbitIn (sites 3 n) (box s n ω) x) x) =
      ∑ C ∈ loops s n ω, ∑ x ∈ C, F C x := by
  rw [← regroup (box_inj s n ω) (box_mem s n ω)]
  apply sum_congr rfl
  intro C h
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  apply sum_congr rfl
  intro y hy
  rw [← orbit_fiber (box_inj ..) (box_mem s n ω) x] at hy
  rw [(mem_filter.mp hy).2]

theorem cycle_square (s : ℝ) (n : ℕ) (ω : Ω) (g : Loc → ℝ) :
    quadratic (physical s n ω) (fun x => g x.val) =
      (∑ C ∈ loops s n ω, (∑ x ∈ C, g x)^2) / V n / V n := by
  have i (x : Point 3 n) :
      (∑ y : Point 3 n, ind (Same (physical s n ω) x y) * (g x.val*g y.val)) =
        g x.val * ∑ y ∈ orbitIn (sites 3 n) (box s n ω) x.val, g y := by
    simp only [Same,eq_iter]
    rw [Finset.sum_coe_sort (sites 3 n) (fun y =>
      ind (∃ k, (box s n ω)^[k] x.val = y) * (g x.val*g y)),orbitIn,sum_filter,mul_sum]
    apply sum_congr rfl
    intro y _
    simp [ind]
  simp only [quadratic,avg,uniform_E,i,vol_eq,← sum_div]
  rw [Finset.sum_coe_sort (sites 3 n) (fun x =>
    g x * ∑ y ∈ orbitIn (sites 3 n) (box s n ω) x, g y),
    by_cycle s n ω (fun C x => g x * ∑ y ∈ C, g y)]
  simp only [← sum_mul,pow_two]

theorem read_square (b : 2*A < side n) (z : peak s n 0 ω ≤ A) :
    quadratic (physical s n ω) (fun x => decode n A x (physical s n ω x)) =
      Phi s n ω / V n / A^2 := by
  simp only [decoded b z]
  rw [cycle_square s n ω (fun x => (lift s n ω x 0:ℝ)/A)]
  simp only [← sum_div,div_pow,← Int.cast_sum,← Finset.sum_apply 0 _ (lift s n ω),
    Phi,energy,D]
  ring

theorem net_cycles (s : ℝ) (n t : ℕ) (ω : Ω) (g : Loc → ℝ) :
    net (physical s n ω) (fun x => g x.val) t =
      (∑ C ∈ loops s n ω, ind (t < C.card) * ∑ x ∈ C, g x) / V n := by
  simp only [net,uniform_E,long_physical,vol_eq]
  rw [Finset.sum_coe_sort (sites 3 n) (fun x => ind (Long (box s n ω) x t)*g x)]
  have e := sum_congr (s₁ := sites 3 n) rfl
    (fun x hx => congrArg (fun a => ind a * g x)
      (propext (long_iff (box_inj ..) (box_mem s n ω) hx t)))
  rw [e,by_cycle s n ω (fun C x => ind (t < C.card)*g x)]
  simp only [mul_sum]

theorem no_short_drift (b : 2*A < side n) (a : (t:ℝ)*A < side n)
    (z : peak s n 0 ω ≤ A) :
    net (physical s n ω) (fun x => decode n A x (physical s n ω x)) t = 0 := by
  simp only [decoded b z]
  rw [net_cycles s n t ω (fun x => (lift s n ω x 0:ℝ)/A)]
  simp only [← sum_div,← Int.cast_sum,← Finset.sum_apply 0 _ (lift s n ω)]
  have p : (∑ C ∈ loops s n ω, ind (t < C.card) * ((D s n ω C 0:ℝ)/A)) =
      ∑ C ∈ loops s n ω, (D s n ω C 0:ℝ)/A := by
    refine sum_congr rfl fun C hc => ?_
    by_cases e : t < C.card
    · rw [ind_true e,one_mul]
    have u : D s n ω C 0 = 0 := by
      by_contra k
      have i := (D_min hc k).trans (D_bound hc 0)
      exact (not_le.mpr a) (i.trans (mul_le_mul (Nat.cast_le.mpr (le_of_not_gt e))
        z (peak_nonneg ..) (Nat.cast_nonneg _)))
    simp [u]
  change (∑ C ∈ loops s n ω, ind (t < C.card) * ((D s n ω C 0:ℝ)/A)) / V n = 0
  rw [p,← sum_div,← Int.cast_sum,← Finset.sum_apply 0 _ (D s n ω),total_D]
  simp

end MarkedCurrent

end PD3
