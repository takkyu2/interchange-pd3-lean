module

public import PD3.AxisMax

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace VectorOrder
open Gap Gap.Wind Marks Pulse Pin TraceArc MarkedCurrent PD3.Dyadic Real
set_option synthInstance.maxSize 512
variable {s H L ε : ℝ} {n r m : ℕ} {d : Fin 3} {ω : Ω} {σ : State n}
  {I : Type} [Fintype I] [DecidableEq I]

def axisValue (n : ℕ) (d : Fin 3) (x y : Point 3 n) :=
  value n (Axis.site d n x) (Axis.site d n y)

def axisTrue (s : ℝ) (n : ℕ) (ω : Ω) (d : Fin 3) (x _ : Point 3 n) :=
  (lift s n ω x.val d:ℝ) / √(V n)

theorem value_fits (d : Fin 3) (x y : Point 3 n) : |axisValue n d x y| ≤ oneMove n :=
  value_le ..

theorem axis_decode (h : peak s n d ω ≤ rangeStep n) (x : Point 3 n) :
    axisValue n d x (physical s n ω x) = axisTrue s n ω d x (physical s n ω x) := by
  have a : code n (rangeStep n) (Axis.site d n x) (Axis.site d n (physical s n ω x))
      (lift s n ω x.val d) := by
    refine ⟨(le_peak s n d ω x.property).trans h,?_⟩
    rw [Axis.site_coe,Axis.site_coe,value_physical]
    simp only [Axis.rot,Axis.first]
    rw [box_word]
    exact word_mod _ _ (history_support s n ω) x.val d
  have e : ∃ i, code n (rangeStep n) (Axis.site d n x) (Axis.site d n (physical s n ω x)) i :=
    ⟨_,a⟩
  rw [axisValue,value,decode,dite_eq_left e,code_unique (step_short n) (Classical.choose_spec e) a,
    oneMove,axisTrue]
  field_simp [(step_pos n).ne']

theorem component_cap (d : Fin 3) (σ : State n) (r : ℕ) :
    BoundedSums σ r (axisValue n d) (cap r (Axis.perm d σ)) := by
  intro x t y u
  have e : paid σ (flow σ (axisValue n d)) x t =
      paid (Axis.perm d σ) (flow (Axis.perm d σ) (value n)) (Axis.site d n x) t := by
    simp only [paid,Marks.flow,axisValue,Axis.perm_iterate,Axis.perm_site]
  rw [e]
  exact cap_range _ _ _ _ y ((Axis.perm_long ..).mpr u)

def adjust (n r : ℕ) (σ : State n) (d : Fin 3) :=
  2*((r:ℝ)/V n)+1/V n+(2*cap r (Axis.perm d σ)+oneMove n)

theorem adjust_nn (n r : ℕ) (σ : State n) (d : Fin 3) : 0 ≤ adjust n r σ d := by
  have := V_pos n
  have := move_pos n
  have := cap_nn r (Axis.perm d σ)
  unfold adjust
  positivity

theorem adjust_mean (hs : 0 < s) (n r : ℕ) :
    (spatialLaw s n).E (fun σ => ∑ d, adjust n r σ d) = 3*priceData s n r := by
  rw [Law.sum _ univ (fun d σ => adjust n r σ d)]
  simp only [adjust,Law.add,Law.const,Law.const_mul,Axis.spatial_iso hs n _ (cap r),
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,priceData]
  norm_num

end VectorOrder

end PD3
