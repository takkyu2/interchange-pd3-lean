module

public import PD3.MatchTicket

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

variable {f : Vertex n s m → ℝ} {c d₀ : ℝ}

def Low (A : Setup) (x : Root n s m) (k : Key s m) (f : Vertex n s m → ℝ)
    (c d₀ : ℝ) :=
  ∀ r i, (i,place x (k.pos r)) ∉ (sample A x.1).unmarked →
    |f (i,place x (k.pos r)) - c| ≤ d₀

theorem twice {a b u : ℝ} (v : |a| ≤ 1) (h : |b| ≤ u) : |2 * a * b| ≤ 2 * u := by
  rw [abs_mul,abs_mul,abs_of_nonneg zero_le_two]
  exact mul_le_mul (mul_le_of_le_one_right zero_le_two v) h (abs_nonneg _) zero_le_two

theorem pairedRow_le (a : Low A x k f c d₀) (q : 0 ≤ d₀) (α : Fin 3) (r : Bool) :
    |pairedRow A α k r x f c| ≤ 6*d₀ := by
  by_cases h : k.start x r ∈ (sample A x.1).unmarked
  · have g (b : Bool) : k.fee A α x r b = 0 := by
      simp only [Key.fee,Probe.bias,mask,ite_eq_left h]
    simp only [pairedRow,g,mul_zero,zero_mul,Law.const,realized_eq,ite_eq_left h,
      add_zero,abs_zero]
    positivity
  have e : |f (k.start x r) - c| ≤ d₀ := a r _ h
  refine (abs_add_le ..).trans ((add_le_add ?_ (twice
    (realized_le _ _ (dir_bound α) _) e)).trans_eq
    (show 2*(d₀+d₀) + 2*d₀ = 6*d₀ by ring))
  refine (Resol.abs_average _ _).trans ?_
  rw [← (Law.coin A.p).const (2*(d₀+d₀))]
  refine Law.mono _ fun b => twice (bias_le _ _ (dir_bound α) _ _) ?_
  have j : k.finish A x r b ∉ (sample A x.1).unmarked :=
    mt (bare_iff _ (fun _ => b) _).mp h
  refine (abs_sub_le _ c _).trans (add_le_add ?_ (by rwa [abs_sub_comm]))
  simp only [Key.finish,Key.start,k.land,Key.landing] at j ⊢
  exact a _ _ j

theorem paired_le (a : Low A x k f c d₀) (q : 0 ≤ d₀) (α : Fin 3) :
    |paired A α k x f c| ≤ 16*d₀ := by
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add (pairedRow_le a q α false) (pairedRow_le a q α true))) ?_).trans_eq
      (show 6*d₀+6*d₀ + 2*(d₀+d₀) = 16*d₀ by ring))
  by_cases h : k.idAt x ∈ (sample A x.1).locked
  · simp only [adjust,GateCharge.off,ite_eq_left h,mul_zero,zero_mul,abs_zero]
    positivity
  rw [k.lock,not_exists] at h
  exact twice (adjust_le _ _ (dir_bound α) _) ((abs_sub_le _ c _).trans
    (add_le_add (a false _ (h false)) (by rw [abs_sub_comm]; exact a true _ (h true))))

def byButton (u : Vec) (j : Button s m) : Key s m := ⟨(j.1,j.2.2),u,j.2.1⟩

theorem Uses.read_ticket (u : P.Uses D R ω l x) (a : P.Wide) (m : P.Near R) (b : Ready P.setup l)
    (h : k.inside R) (α : Fin 3) (z : Vec) (q : 0 ≤ d₀)
    (p : Low P.setup x k (P.render α ω x) (P.target α z ω) d₀) :
    |P.mix (P.ticket α k z) ω +
      2 * flow (sample P.setup x.1) (direction α) (k.idAt x) * P.discrepancy α z ω| ≤
        16 * d₀ := by
  by_cases g : k.bit x = true
  · rw [discrepancy,u.ticket_mix a m h g]
    exact paired_le p q α
  rw [u.ticket_idle a h g,idle_flow _ _ (sample_thin b u.2.1.1) g,mul_zero,zero_mul,
    add_zero,abs_zero]
  positivity

theorem Uses.site_mix (u : P.Uses D R ω l x) (α : Fin 3) (z v : Vec) :
    P.mix (P.anchoredFee α z v) ω =
      ∑ j : Button s m, P.mix (P.ticket α (byButton v j) z) ω := by
  rw [← P.mix_sum univ (fun j : Button s m => P.ticket α (byButton v j) z)]
  refine P.mix_eq fun y _ g => ?_
  have t : Pool.usable P.setup (P.src y).2.1 (moveRoot v (P.src y).2.2).1 := (u.1 y g).1.1
  rw [anchoredFee,score,ite_eq_left t]
  rfl

end Panel
end Gap.Sync

end PD3
