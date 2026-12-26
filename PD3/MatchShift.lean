module

public import PD3.MatchOrigin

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

theorem chain_bound {E : ℝ} {g : Vec → ℝ} (h : Close R z v)
    (e : ∀ u w, Close R z u → Close 1 u w → |g w - g u| ≤ E) :
    |g v - g z| ≤ R * E := by
  induction R generalizing v with
  | zero =>
    have m : v = z := by ext i; have := abs_le.mp (h i); omega
    simp [m]
  | succ R ih =>
    have b : Close (R+1) 0 (v-z) := by
      intro i
      simpa only [Pi.zero_apply,Pi.sub_apply,zero_sub,abs_neg] using h.symm i
    obtain ⟨u,p,q⟩ := previous b
    have c : Close R z (u+z) := by simpa only [zero_add] using p.translate z
    have d : Close 1 (u+z) v := by simpa only [sub_add_cancel] using q.translate z
    refine (abs_sub_le _ (g (u+z)) _).trans ((add_le_add
      (e _ _ (c.mono (Nat.le_succ _)) d)
      (ih c (fun x y a => e x y (a.mono (Nat.le_succ _))))).trans_eq ?_)
    push_cast
    ring

def fieldSum (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3)
    (z : Vec) (R : ℕ) (x : Root n s m) :=
  ∑ u ∈ cube z R, distance A l α (moveRoot u x)

theorem fieldSum_nn (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3)
    (z : Vec) (R : ℕ) (x : Root n s m) : 0 ≤ fieldSum A l α z R x :=
  sum_nonneg fun _ _ => distance_nn ..

theorem fieldSum_le (a : Ready A l) (α : Fin 3) (x : Root n s m) (h : Close R z v) :
    |Pool.anchor A l α (moveRoot v x) - Pool.anchor A l α (moveRoot z x)| ≤
      R * fieldSum A l α z R x := by
  refine chain_bound (g := fun u => Pool.anchor A l α (moveRoot u x)) h ?_
  intro u w b q
  refine le_trans (b := distance A l α (moveRoot u x)) ?_
    (single_le_sum (f := fun y => distance A l α (moveRoot y x))
      (fun _ _ => distance_nn ..) (in_cube.mpr b))
  by_cases f : Pool.usable A l x.1
  · simp only [moveRoot,Pool.anchor,distance,f,ite_true]
    have r := (chosen a f).2
    obtain ⟨g,t,m₀,k,_⟩ := a
    exact anchor_step (world n) _ g t (by omega) k r (electric A α x.1) (at_dist x.2 q)
  simp [moveRoot,Pool.anchor,distance,f]

def Wide (P : Panel Ω s m) :=
  ∀ y, Ready P.setup (P.src y).2.1

theorem team_wide {σ : ℝ} {ok : Both n t s m → Prop}
    (a : Ready A l) (b : Ready A L) : (team A ρ σ l L H ok).Wide := by
  rintro (x|y)
  · exact a
  exact b

def spreads (P : Panel Ω s m) (α : Fin 3) (z : Vec) (R : ℕ) (ω : Ω) :=
  fieldSum P.setup (P.src ω).2.1 α z R (P.src ω).2.2

theorem spreads_nn (P : Panel Ω s m) (α : Fin 3) (z : Vec) (R : ℕ) (ω : Ω) :
    0 ≤ P.spreads α z R ω := fieldSum_nn ..

theorem slope_mix (w : P.Wide) (b : P.Bounded) (α : Fin 3) (h : Close R z v) (ω : Ω) :
    |P.mix (P.slopeAt α v) ω - P.mix (P.slopeAt α z) ω| ≤
      2 * (R * avg P.prob P.window (P.spreads α z R) ω) := by
  unfold mix
  rw [← filtered_sub]
  have g := P.mix_control b (ω := ω)
    (f := fun y => P.slopeAt α v y - P.slopeAt α z y) (g := fun _ => 0)
    (h := fun y => R * P.spreads α z R y)
    (fun y => mul_nonneg (Nat.cast_nonneg _) (P.spreads_nn ..))
  rw [mix_const,abs_zero,zero_add,Pool.avg,Law.cond_mul] at g
  refine g ?_
  intro y _ _
  simp only [sub_zero,slopeAt,sub_sub_sub_cancel_right]
  exact fieldSum_le (w y) α _ h

def discrepancy (P : Panel Ω s m) (α : Fin 3) (z : Vec) (ω : Ω) :=
  P.target α z ω - P.mix (P.slopeAt α z) ω

theorem target_cost (w : P.Wide) (p : P.ClearFor D R) (q : P.Near R) (g : P.keep ω)
    (h : Close H 0 z) (a : H+M ≤ R)
    (d : locationBound P.setup (P.src ω).2.1 (moveRoot z (P.src ω).2.2) ≤ M)
    (α : Fin 3) :
    |P.discrepancy α z ω| ≤ (2*(M:ℝ)+2) * avg P.prob P.window (P.spreads α z M) ω := by
  let x := (P.src ω).2.2
  have u := P.focus_source _ _ p g
  obtain ⟨v,t,k,e⟩ := u.target_site (w ω) z d
  have f := u.first_bound p.2.2.2 q (h.extend t a) k α
  rw [e] at f
  have m : avg P.prob P.window (P.spreadAt α v) ω ≤
      avg P.prob P.window (P.spreads α z M) ω := by
    refine avg_mono _ _ _ fun y _ _ => ?_
    exact single_le_sum (f := fun i => P.spreadAt α i y)
      (fun i _ => distance_nn ..) (in_cube.mpr t)
  apply (abs_sub_le _ (P.mix (P.slopeAt α v) ω) _).trans
  exact (add_le_add (f.trans (mul_le_mul_of_nonneg_left m zero_le_two))
    (slope_mix w p.2.2.2 α t ω)).trans_eq (by ring)

end Panel
end Gap.Sync

end PD3
