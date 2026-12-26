module

public import PD3.MatchEarn
public import PD3.MatchTrap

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

def pinEquiv (n : ℕ) (s : ℝ) (m : ℕ) : (Point 3 n × Button s m) ≃ Indices 3 n s m where
  toFun z := pinAt z.1 z.2
  invFun i := ((bond i.2.1).x,i.1,i.2.1.val.2,i.2.2)
  left_inv _ := rfl
  right_inv i := by simp only [pinAt,recover]

theorem pin_sum (f : Indices 3 n s m → ℝ) :
    (∑ x, ∑ i, f (pinAt x i)) = ∑ i, f i := by
  have a := Equiv.sum_comp (pinEquiv n s m) f
  rw [Fintype.sum_prod_type] at a
  exact a

theorem pin_flow (w : Pool.usable A l o) (α : Fin 3) (x : Point 3 n) :
    (∑ i, flow (sample A o) (direction α) (pinAt x i)) = sceneFlow α o x := by
  let t (y : Point 3 n) : ℝ := if y = x then 1 else 0
  have e := flow_eq (sample A o) (direction α) t
  rw [← pin_sum,show (sample A o).current (direction α) = sceneFlow α o from
    Harmonic.flow_base (Harmonic.many_pins w.1) A.p α] at e
  have d (y : Point 3 n) (i : Button s m) : ((sample A o).C.edge (pinAt y i)).x = y := rfl
  simpa only [d,t,mul_ite,mul_one,mul_zero,← ite_sum_zero,sum_ite_eq',mem_univ,ite_true] using e

def score (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3) (t : ℝ) (x : Root n s m) :=
  if Pool.usable A l x.1 then ∑ i, toll (sample A x.1) (direction α) (electric A α x.1)
    (shift A l α x.1) t (pinAt x.2 i)
  else 0

def liveFlow (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3) (x : Root n s m) :=
  if Pool.usable A l x.1 then sceneFlow α x.1 x.2 else 0

theorem score_change (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3)
    (t a : ℝ) (x : Root n s m) :
    score A l α t x = score A l α a x + 2 * liveFlow A l α x * (t-a) := by
  unfold score liveFlow
  by_cases w : Pool.usable A l x.1
  · simp only [ite_eq_left w,toll_move _ _ _ _ t a,sum_add_distrib,← sum_mul,← mul_sum,
      pin_flow w]
  simp [w]

theorem score_sum (a : Ready A l) (α : Fin 3) (o : draw n s m) :
    (∑ x, score A l α 0 (o,x)) =
      if Pool.usable A l o then referenceMean (table n s m) (direction α) A.p o else 0 := by
  by_cases w : Pool.usable A l o
  · have y : (sample A o).P = face (table n s m).circuit.first o.1 :=
      congrArg (face _) (Harmonic.sites_base (Harmonic.many_pins w.1) A.p)
    simp only [score,ite_eq_left w]
    rw [pin_sum,toll_sum _ _ _ _ (shift_spec a w α).1,
      ← corrector_identity _ (sample_thin a w).active,y]
    rfl
  simp [score,w]

end Panel
end Gap.Sync

end PD3
