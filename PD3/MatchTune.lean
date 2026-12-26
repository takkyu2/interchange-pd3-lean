module

public import PD3.MatchDilation

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Harmonic (Vertex around moving)
namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}

variable {β γ δ ε η : ℝ} {h k : ℕ}

theorem small_factor (p : 0 < ε) (q : 0 < δ) (x : ℝ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a*x ≤ ε ∧ a^4/2 ≤ δ := by
  let a := min 1 (min (ε/(|x|+1)) δ)
  have t : 0 < a := by unfold a; positivity
  have y : a ≤ 1 := min_le_left ..
  have b := le_trans (min_le_right 1 _) (min_le_left (ε/(|x|+1)) δ)
  have d : a ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a,t,y,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left ((le_abs_self x).trans
      (le_add_of_nonneg_right zero_le_one)) t.le).trans ((le_div_iff₀ (by positivity)).mp b)
  · have e : a^4 ≤ a^1 := pow_le_pow_of_le_one t.le y (by decide)
    rw [pow_one] at e
    linarith

theorem tune (p : 0 < A.p) (s β : ℝ) {j : ℝ}
    (c : 0 < ε) (d : 0 < δ) (e : δ ≤ 1) (y : 0 < η) (f : η ≤ 1)
    (w : 1 ≤ j) (v : γ^2 / 2^(2*h) ≤ η^10)
    (l : allowance j / j^k ≤ δ^8/4)
    (i : δ * expense A s β (spanAt h) ≤ ε)
    (u : η * flowBound A s β k ≤ ε) :
    ∃ (K : ℕ) (C a : ℝ), 0 < a ∧ a ≤ 1 ∧ Precision A s h k K j C a δ η (γ^2) ∧
      feeBudget A s β h k K C a δ η ≤ 8*ε := by
  let b := δ^8/4
  have r : 0 < b := by unfold b; positivity
  let D := Sync.count (spanAt h+1)
  obtain ⟨K,t⟩ := pow_unbounded_of_one_lt (D*allowance 2/b) (by norm_num : (1:ℝ)<2)
  have n : D*(allowance 2/2^K) ≤ b := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm b]
    exact ((div_lt_iff₀ r).mp t).le
  let C := clockCost s A.p 1 / b
  have m := cost_positive s A.p 1
  have z : 0 < C := by unfold C; positivity
  have z₀ : clockCost s A.p 1 / C ≤ b := by
    rw [div_le_iff₀' z]
    exact (div_mul_cancel₀ _ r.ne').ge
  obtain ⟨a,q,α,hq,ha⟩ := small_factor c r (chargeBound A s β h K C)
  refine ⟨K,C,a,q,α,⟨p,d,e,y,f,w,z,v,?_,?_⟩,?_⟩
  · refine (add_le_add ha (add_le_add l (add_le_add n z₀))).trans_eq ?_
    unfold b
    ring
  · exact ha.trans (by unfold b; linarith [show 0 < δ^8 by positivity])
  unfold feeBudget
  linarith only [i,u,hq]

theorem precision_exists (s β : ℝ) (b : 1 < A.B) (p : 0 < A.p)
    (e : 0 < ε) (y : 0 < γ) (g : γ ≤ 1) {U : ℕ → Prop} (v : ∀ᶠ h in atTop, U h) :
    ∃ (h k K : ℕ) (j C a δ η : ℝ), U h ∧ 0 < a ∧ a ≤ 1 ∧
      Precision A s h k K j C a δ η (γ^2) ∧ feeBudget A s β h k K C a δ η ≤ 8*ε := by
  have i := (expense_limit A s β).comp (scale_top b)
  obtain ⟨k,d,h,z,l⟩ := ((scale_top b |>.eventually v).and
    ((base_loss b).and (((tendsto_order.mp i).2 _ e).and
      ((tendsto_order.mp (flow_limit b s β)).2 _ e)))).exists
  have x : (1:ℝ) < A.B := by exact_mod_cast b
  have n : 0 < (A.B:ℝ) := by linarith
  have u : 0 < truncError (indexScale A k) := by unfold truncError; positivity
  have w : 0 < fluxError A k := by unfold fluxError; positivity
  have q : truncError (indexScale A k) ≤ 1 :=
    div_le_self zero_le_one (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  have t : fluxError A k ≤ 1 :=
    div_le_self zero_le_one (one_le_pow₀ (one_le_pow₀ x.le))
  obtain ⟨K,C,a,r,c,m,v⟩ := tune p s β e u q w t (base_one A) (exponent_ok b k y g) h z.le l.le
  exact ⟨_,_,_,_,_,_,_,_,d,r,c,m,v⟩

end Panel
end Gap.Sync

end PD3
