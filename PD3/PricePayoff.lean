module

public import PD3.PriceCost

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

open CurrentBand Canopy Wind Marks
namespace Price
variable {q e h i : ℕ} {β ε δ : ℝ} {w : ℕ → ℝ}
set_option synthInstance.maxSize 1024

theorem Suitable.waves (a : Suitable s A β q) :
    Valued s A β (fun _ _ _ α o => wavesCost A 0 α o) := by
  obtain ⟨hs,_,hp,h,b,_⟩ := a.1.1
  refine ⟨β^4,fun w u => ?_⟩
  have g := (scale_const (by norm_num : (1:ℝ) ≤ 2)).mul u
  obtain ⟨j,Q,t⟩ := a.2.1.fee hs A.B A.k g
  obtain ⟨P,r⟩ := a.2.2.2.1.short hs hp (by linarith) g j β
  refine ⟨max Q P,?_⟩
  filter_upwards [t,r,logSide_top.eventually (eventually_ge_atTop 1)] with n e f z
  intro ρ y
  filter_upwards [e ρ (weaker y z (le_max_left ..)),f ρ (weaker y z (le_max_right ..))]
    with m c x l _ d α
  let μ := lot n s ρ A.p m
  let F := spatial (block A l α (steps j n))
  let G : draw n s m → ℝ := wavesCost A (steps j n) α
  have v := V_pos n
  refine ⟨fun _ => β,fun o => V n*|F o-μ.E F| + G o,fun _ => b.le,fun _ =>
    add_nonneg (mul_nonneg v.le (abs_nonneg _)) (waves_nn ..),?_,(Law.const ..).le,?_⟩
  · intro o h
    have u : F o ≤ β+|F o-μ.E F| := by
      have t : μ.E F ≤ β := block_mean d _ α
      linarith only [t,le_abs_self (F o-μ.E F)]
    change wavesCost A 0 α o ≤ V n * β + (V n * |F o - μ.E F| + G o)
    rw [wave_split (steps j n) h]
    exact (add_le_add (mul_le_mul_of_nonneg_left u v.le) le_rfl).trans_eq
      (by rw [mul_add,add_assoc])
  rw [Law.add,Law.const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (x l d α) v.le)
    ((late_mean d _ α).trans (c α))).trans_eq ?_
  ring

theorem Suitable.tariff_bound (a : Suitable s A β q) :
    Valued s A β (fun _ _ l α => tariffCost A 0 l α) := by
  have t := a.waves.left (by positivity : 0 ≤ (2:ℝ)*(1+64^A.k))
  have u := (high_price s β A).left (by norm_num : (0:ℝ) ≤ 2)
  have v := ((t.add u).left (by norm_num : (0:ℝ) ≤ 11000000000)).scale
    (by unfold compareCost capacityCost;positivity : 0 ≤ 16*compareCost A.B)
  refine v.change fun n m l _ α o _ => ?_
  unfold tariffCost scenePrice testPrice Tent.tailPrice
  rw [pow_zero,div_one]
  exact le_rfl

theorem Suitable.whole (a : Suitable s A β q) :
    Valued s A β (fun _ _ l α => full A l α) := by
  obtain ⟨hs,_,hp,_⟩ := a.1.1
  have c := clock_a s β A 2
  have d := (toll_price s β A).scale (meterCost_nn A.B
    (by positivity : 0 ≤ 32*s/A.p) hp)
  have e := a.tariff_bound.scale (by unfold Probe.wireLoss;positivity :
    0 ≤ 8 * Probe.wireLoss (32*s/A.p) A.p)
  have y := (((c.scale (by positivity : 0 ≤ 4 / A.p)).add d).add e).add a.net
  exact (c.left (by norm_num : (0:ℝ) ≤ 2)).add (y.left (by norm_num : (0:ℝ) ≤ 32))

theorem Suitable.income (a : Suitable s A β q) :
    Valued s A β (fun _ _ l α => Panel.income A l α) := by
  refine a.whole.change fun n m l v α o h => ?_
  rw [Panel.income,ite_eq_left h]
  obtain ⟨g,b,e,c,f,r,p,hs,hp,k,hq,l',t⟩ := v
  exact stopped_upper g b e c f r p hs hp k hq t h.1 h.2 α

end Price
end Gap.Sync

end PD3
