module

public import PD3.PriceSpatial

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

open Panel
variable {k : Key s m} {T : ℕ}

theorem active_flow (j : Ready A l) (p : Sound A l D R x) (α : Fin 3) (k : Key s m) :
    flow (sample A x.1) (direction α) (k.idAt x) =
    -(k.fee A α x false (k.trueBit x) + k.fee A α x true (k.trueBit x)) := by
  rw [flow_pair _ _ (sample_thin j p.1)]
  change -(realized (sample A x.1) (direction α) (k.idAt x,((table n s m).edge (k.idAt x)).x) +
    realized (sample A x.1) (direction α) (k.idAt x,((table n s m).edge (k.idAt x)).y)) = _
  rw [k.on_left,k.on_right]
  rfl

theorem single_flow (j : Ready A l) (w : Ready A L)
    (p : Sound A l D R x) (q : Sound A L D R y)
    (e : See H x y) (h : Room D R H n t) (v : k.inside R) (α : Fin 3) :
    flow (sample A x.1) (direction α) (k.idAt x) =
      flow (sample A y.1) (direction α) (k.idAt y) := by
  have a := h.1
  unfold Depth.span at a
  obtain ⟨b,c⟩ := k.seen e v (by omega)
  by_cases u : k.bit x = true
  · rw [active_flow j p,active_flow w q,c,k.fee_pair p q e h v u,k.fee_pair p q e h v u]
  rw [idle_flow _ _ (sample_thin j p.1) u,idle_flow _ _ (sample_thin w q.1)
    (show k.bit y ≠ true by rwa [← b])]

theorem local_flow (j : Ready A l) (w : Ready A L)
    (p : Sound A l D R x) (q : Sound A L D R y)
    (e : See H x y) (h : Room D R H n t) (v : Close T 0 z) (b : T+1 ≤ R) (α : Fin 3) :
    liveFlow A l α (moveRoot z x) = liveFlow A L α (moveRoot z y) := by
  have u : Pool.usable A l (moveRoot z x).1 := p.1
  have r : Pool.usable A L (moveRoot z y).1 := q.1
  rw [liveFlow,liveFlow,ite_eq_left u,ite_eq_left r,← pin_flow u,← pin_flow r]
  exact sum_congr rfl fun i _ => single_flow j w p q e h (k := byButton z i)
    (fun t => (v.tri ((byButton z i).between false t)).mono b) α

theorem flow_cap (j : Ready A l) (α : Fin 3) (x : Root n s m) :
    |liveFlow A l α x| ≤ 2*ceilingW n := by
  by_cases h : Pool.usable A l x.1
  · exact (liveFlow_bound j α x).trans (mul_le_mul_of_nonneg_left (h.1.2.2 _) zero_le_two)
  rw [liveFlow,ite_eq_right h,abs_zero]
  unfold ceilingW
  positivity

def smoothed (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3) (T : ℕ) (x : Root n s m) :=
  smear T (fun y => liveFlow A l α (x.1,y)) x.2

theorem smooth_eq (j : 0 < T) (e : 2*T < side n) (x : Root n s m) :
    smoothed A l α T x = T * (tentLaw j).E (fun i => liveFlow A l α (moveRoot i.val x)) := by
  rw [show (fun i : Cube T => liveFlow A l α (moveRoot i.val x)) =
    fun i => (fun y => liveFlow A l α (x.1,y)) (atPos i.val x.2) from rfl,
    tent_eval j x.2 e (fun y => liveFlow A l α (x.1,y)),smoothed,smear,Tent.convolve,← mul_div_assoc,mul_sum,sum_div]
  exact sum_congr rfl fun y _ => by unfold Tent.weight Tent.coef; ring

theorem smooth_bound (a : Ready A l) (j : 0 < T) (e : 2*T < side n) (x : Root n s m) :
    |smoothed A l α T x| ≤ T * (2*ceilingW n) := by
  rw [smooth_eq j e,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((exp_abs ..).trans
    (((tentLaw j).mono fun _ => flow_cap a _ _).trans_eq (Law.const ..))) (Nat.cast_nonneg _)

theorem smooth_reads (a : Ready A l) (j : 0 < T) (v : T+1 ≤ R) (α : Fin 3) :
    Reads A l R (smoothed A l α T) := by
  intro D H h x y p q e
  have b := h.1
  have f := h.2.2.1
  unfold Depth.span at b
  have k : 2*T < side n := by omega
  rw [smooth_eq j k,smooth_eq j k]
  exact congrArg (fun t : ℝ => T*t) ((tentLaw j).congr fun i =>
    local_flow a a p q e h (in_cube.mp i.property) v α)

end Price
end Gap.Sync

end PD3
