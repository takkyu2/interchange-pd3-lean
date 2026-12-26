module

public import PD3.Relabel
public import PD3.VectorExchange
public import PD3.RaisedError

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

open ProbabilityTheory

def xLength (s : ℝ) (n : ℕ) (ω : Ω) (x : I → Point 3 n) :=
  receipt (physical s n ω) x (mass n)

def xVector (s : ℝ) (n : ℕ) (ω : Ω) (x : I → Point 3 n) (i : I) (d : Fin 3) :=
  receipt (physical s n ω) x (axisTrue s n ω d) i

def xRead (s : ℝ) (n r : ℕ) (f : Test I) (ω : Ω) :=
  (batch I (Point 3 n)).E fun x => f (liveSet s n ω r x) (Marks.order (physical s n ω) x)
    (xLength s n ω x) (xVector s n ω x)

def xRot (d : Fin 3) (f : Test I) : Test I :=
  fun S ρ a b => f S ρ a (fun i j => b i (Axis.swap d j))

def readState (r : ℕ) (f : Test I) (σ : State n) (g : Loc → Loc) :=
  (batch I (Point 3 n)).E fun x => f (roster σ x r) (Marks.order σ x)
    (receipt σ x (mass n)) (fun i d => receipt σ x (fun v _ => (g v.val d:ℝ) / √(V n)) i)

theorem xRead_meas (s : ℝ) (n r : ℕ) (f : Test I) : Measurable (xRead s n r f) :=
  measurable_obs s n (fun _ σ => readState r f (restrictBox n σ))

theorem xRead_iso (hs : 0 < s) (d : Fin 3) (n r : ℕ) (f : Test I) :
    IdentDistrib (xRead s n r f) (xRead s n r (xRot d f)) (law 3 s) (law 3 s) := by
  have e (σ : State n) (g : Loc → Loc) :
      readState r f (Axis.perm d σ) (Axis.conjugate d g) =
        readState r (xRot d f) σ g := by
    have h : Semiconj (Axis.site d n) σ (Axis.perm d σ) := fun _ => (Axis.perm_site ..).symm
    unfold readState
    rw [← relabel_batch (Axis.site d n)]
    simp only [relabel_roster h,relabel_order h,relabel_receipt h,Axis.site_coe,
      Axis.conjugate,comp_apply,Axis.rot_twice,xRot,mass]
    rfl
  have v := Axis.observation_iso hs n d (readState r f)
  simp only [e] at v
  exact v

def xComponent (s : ℝ) (n r : ℕ) (d : Fin 3) (f : Finset I → (I → ℝ) → ℝ) :=
  xRead s n r (fun S _ _ b => f S (fun i => b i d))

theorem component_iso (hs : 0 < s) (d : Fin 3) (n r : ℕ) (f : Finset I → (I → ℝ) → ℝ) :
    IdentDistrib (Marks.incoming s n r f) (xComponent s n r d f) (law 3 s) (law 3 s) := by
  have v := xRead_iso hs d n r (fun S _ _ b => f S (fun i => b i 0))
  unfold xRot at v
  simp only [Axis.first] at v
  exact v

end VectorOrder

end PD3
