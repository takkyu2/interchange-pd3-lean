module

public import PD3.MatchLabels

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

def vertexCost (A : Setup) (α : Fin 3) (o : draw n s m) (z : Vertex n s m) :=
  ind (z ∈ (sample A o).slit o.2.1 univ) + (sample A o).heatAt (electric A α o) z

theorem vertex_nonneg (A : Setup) (α : Fin 3) (o : draw n s m) (z : Vertex n s m) :
    0 ≤ vertexCost A α o z := by
  exact add_nonneg (by unfold ind; split <;> norm_num) (Probe.heat_nonneg ..)

theorem vertex_sum (A : Setup) (α : Fin 3) (o : draw n s m) :
    ∑ z, vertexCost A α o z ≤
      sumW (table n s m) o.2.1 2 + (sample A o).bareWork (electric A α o) := by
  unfold vertexCost ind
  rw [sum_add_distrib]
  refine add_le_add ?_ le_rfl
  let U := (sample A o).slit o.2.1 univ
  refine le_trans (b := ∑ _ ∈ U, (1:ℝ)) ?_ ?_
  · refine (sum_subset (subset_univ U) (fun z _ h => ?_)).symm.trans_le ?_
    · exact ite_eq_right h
    exact sum_le_sum fun z _ => by split <;> norm_num
  have q := counted_slits (sample A o) (h := o.2.1) (fun _ => 1) (fun _ => zero_le_one)
  refine q.trans (sum_le_sum fun x _ => ?_)
  rw [mul_one]
  exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_self_pow₀ (one_weight (sample A o).C o.2.1 x) (by decide))

theorem vertex_hit (A : Setup) (α : Fin 3) (r : Bool) (v : k.bit x = true) :
    vertexCost A α x.1 (k.start x r) = 1 + (Law.coin A.p).E
      (fun b => (k.delta A α x r b)^2) := by
  have u : k.start x r ∈ (sample A x.1).slit x.1.2.1 univ :=
    (Probe.in_slit ..).mpr ⟨mem_univ _,k.on_edge x r,v⟩
  rw [vertexCost,ind,ite_eq_left u,Probe.heatAt,
    one_bit _ _ (fun y => (electric A α x.1 y - electric A α x.1 (k.start x r))^2),← k.rate A v]
  rfl

def tally (A : Setup) (α : Fin 3) (j : Label R s m) (x : Root n s m) :=
  vertexCost A α x.1 (address x j)

theorem tally_nonneg (A : Setup) (α : Fin 3) (j : Label R s m) (x : Root n s m) :
    0 ≤ tally A α j x := vertex_nonneg ..

def budget (P : Panel Ω s m) (α : Fin 3) (j : Label R s m) (ω : Ω) :=
  avg P.prob P.window (remove P.keep fun y => tally P.setup α j (P.src y).2.2) ω

theorem budget_nonneg (P : Panel Ω s m) (α : Fin 3) (j : Label R s m) (ω : Ω) :
    0 ≤ P.budget α j ω := by
  have q : 0 = avg P.prob P.window (fun _ => 0) ω := by simp [Pool.avg,Law.cond,Law.E]
  refine q.trans_le (avg_mono _ _ _ fun y _ _ => ?_)
  exact mul_nonneg (by unfold ind; split <;> norm_num) (tally_nonneg ..)

def Bounded (P : Panel Ω s m) := ∀ w, 0 < P.prob.mass w → |P.tag w| ≤ 1

theorem mean_mix_sq (P : Panel Ω s m) (h : P.Bounded) (p : 0 < P.prob.mass ω)
    (μ : Law Bool) (f : Bool → Ω → ℝ) :
    μ.E (fun b => (P.mix (f b) ω)^2) ≤
      4 * avg P.prob P.window (remove P.keep (fun y => μ.E (fun b => (f b y)^2))) ω := by
  refine (μ.mono fun b => filtered_square _ _ _ h (f b) p).trans_eq ?_
  rw [Law.const_mul]
  congr 1
  unfold Pool.remove
  simp only [Law.E,Fintype.sum_bool,mul_add,
    mul_left_comm (ind _) (μ.mass _),Pool.avg,Law.cond_mul,Law.cond_add]

theorem Uses.mix_cost (u : P.Uses D R ω l x) (g : P.Bounded) (p : 0 < P.prob.mass ω)
    (α : Fin 3) (j : Label B s m) (h : (mark j).inside R) (v : (mark j).bit x = true) :
    (Law.coin P.setup.p).E (fun b => (P.mix (P.changeAt α (mark j) j.2 b) ω)^2) ≤
      4 * P.budget α j ω := by
  refine (P.mean_mix_sq g p _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine avg_mono _ _ _ fun y _ e => ?_
  have w := ((mark j).seen (u.see e) h (Nat.le_of_succ_le u.large)).1.symm.trans v
  simp only [remove,tally,address,vertex_hit _ _ _ w,changeAt]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (by unfold ind; split <;> norm_num)

end Panel
end Gap.Sync

end PD3
