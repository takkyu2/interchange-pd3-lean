module

public import PD3.AtlasShift
public import PD3.LocalPatch

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j k r R : ℕ} (C : Chart 3 N G)


variable {O : Finset X} {x y z : X} {u : Coord 3} {H : ℕ}

/-- Free site near a centre which works for every permitted cut. -/
def port (B J R H : ℕ) (O : Finset X) (x y : X) :=
  y ∉ O ∧ ∃ z, G.dist x z ≤ H ∧ ¬blocked C B J R O z ∧ G.dist z y ≤ 16

theorem port_exists (g : RangeOK B N J) (s : 4*r < N)
    (f : Frequent G r H (blocked C B J R O)) (x : X) :
    ∃ y, port C B J R H O x y := by
  have l := ray_start C (C.root x) r
  rw [C.repr] at l
  obtain ⟨z,_,d,h⟩ := f _ (wide_ray C _ s) x l
  have b : ¬Alarm.red C B J R O z := by
    rintro ⟨i,m,t⟩
    exact h (blocked_of_atom C rfl m t)
  obtain ⟨y,w,m⟩ := Alarm.green_site C g b
  exact ⟨y,m,z,d,h,mem_ball.mp w⟩

theorem port_mono {t : X} (m : port C B J R H O x y)
    (a : G.dist t x ≤ r) (b : r+H ≤ k) : port C B J R k O t y := by
  obtain ⟨e,z,d,g,w⟩ := m
  exact ⟨e,z,(C.triangle a d).trans b,g,w⟩

theorem half_osc (f : X → ℝ) (g : RangeOK B N J) (a : Ample B)
    (k : j ≤ J) (w : 2*r+16 ≤ B^j) (b : 16 ≤ R)
    (l : Close (2*r) u (C.root x)) (h : ¬C.irregular B J R O x)
    (d : G.dist x y ≤ 16) (m : y ∉ O) :
    |f y - C.value B O f j (anchor B j u)| ≤ osc G B j R O f x := by
  obtain ⟨z,eq,t⟩ := C.near d
  have q := t.mono b
  have y₀ : C.proj z ∉ O := eq.symm ▸ m
  have r₀ (i : ℕ) (v : i ≤ j) :
      |f y - C.value B O f i (anchor B i z)| ≤ ∑ l ∈ range i, fluct G B R O f x l := by
    induction i with
    | zero => simp [anchor,Chart.value,C.pick_free _ y₀,eq]
    | succ i ih =>
      rw [sum_range_succ]
      exact (abs_sub_le _ _ _).trans (add_le_add (ih (by omega))
        (C.transfer f g a le_rfl (by decide) (by omega) h q))
  rw [osc,sum_range_succ]
  exact (abs_sub_le _ _ _).trans (add_le_add (r₀ j le_rfl)
    (C.compare_anchor f g a le_rfl (by decide) k h q (close_anchor g.base (l.extend t w))))

include C in
theorem osc_local (f : X → ℝ) (b : 0 < B) (d : G.dist x z ≤ 2*r) :
    osc G B j R O f z ^ 2 ≤ 4*pathFactor B^2*charge G O f x (radius B j r R) := by
  let v := charge G O f x (radius B j r R)
  have p (i) (hi : i ∈ range (j+1)) : patch G B R O f z i ≤ v :=
    C.charge_le O f d (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right b (Nat.le_of_lt_succ (mem_range.mp hi)))) _) _)
  have q : ∑ i ∈ range (j+1), (1/16:ℝ)^i * patch G B R O f z i ≤ 2*v := by
    refine (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (p i hi)
      (show 0 ≤ (1/16:ℝ)^i by positivity))).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (geometric_le (by norm_num) (by norm_num) _)
      (charge_nonneg ..)
  exact (osc_sq ..).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)).trans_eq
      (by unfold v; ring))

theorem compare_ports (f : X → ℝ) (g : RangeOK B N J) (a : Ample B)
    (k : j ≤ J) (w : 2*r+16 ≤ B^j) (b : 16 ≤ R)
    (p : port C B J R (2*r) O x y) (q : port C B J R (2*r) O x z) :
    (f y - f z)^2 ≤ 16*pathFactor B^2*charge G O f x (radius B j r R) := by
  have t := g.atScale k
  have bp : 0 < B := by linarith [g.base]
  obtain ⟨D,u,e,i,h⟩ := reroot C (by omega) x (show 2*r ≤ N/2 by omega)
  have v (y) (p : port C B J R (2*r) O x y) :
      (f y - D.value B O f j (anchor B j u))^2 ≤
        4*pathFactor B^2*charge G O f x (radius B j r R) := by
    obtain ⟨m,l,d,s,t⟩ := p
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (half_osc D f g a k w b
      (h _ d) (usable C e s) t m) 2).trans (osc_local C f bp d)
  have j₀ := sq_nonneg ((f y - D.value B O f j (anchor B j u)) +
    (f z - D.value B O f j (anchor B j u)))
  linarith only [j₀,v _ p,v _ q]

end Gap

end PD3
