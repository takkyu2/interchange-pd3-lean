module

public import PD3.MatchPoisson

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

open Wind CurrentBand
variable {h : ℕ} {β σ δ ε : ℝ} {ok : Both n t s m → Prop}

def SmallOn (μ : Law Ω) (δ D : ℝ) (g : Ω → ℝ) :=
  ∀ w : Ω → ℝ, Scarce μ δ w → μ.E (fun x => w x * |g x|) ≤ D

theorem SmallOn.on_support {μ : Law Ω} {f w : Ω → ℝ} {C : ℝ}
    (g : SmallOn μ δ C f) (d : 0 < δ) (e : δ ≤ 1)
    (p : ∀ x, 0 ≤ w x) (y : ∀ x, 0 < μ.mass x → w x ≤ 1)
    (j : μ.E w ≤ δ^8) : μ.E (fun x => w x * |f x|) ≤ C := by
  let r x := min 1 (w x)
  have a : Scarce μ δ r := ⟨d,e,fun x => le_min zero_le_one (p x),fun _ => min_le_left _ _,
    (μ.mono fun x => min_le_right _ _).trans j⟩
  exact (μ.congr_on (g := fun x => r x * |f x|) (fun x h => by
    unfold r; rw [min_eq_right (y x h)])).trans_le (g r a)

theorem cost_pass (a : P.Bounded) (b : Unbiased P.prob P.tag P.window)
    {f : Ω → ℝ} {C : ℝ} (g : SmallOn P.prob δ C f) (d : 0 < δ) (e : δ ≤ 1)
    (j : P.prob.prob (fun x => ¬P.keep x) ≤ δ^8) :
    |P.prob.E (fun x => P.tag x * f x) - P.prob.E (P.mix f)| ≤ 4*C := by
  let r := balance P.prob P.window P.keep P.tag
  let w x := (1/4:ℝ)*|P.tag x - r x|
  have u : P.prob.E w ≤ δ^8 := by
    have h := balance_near P.prob P.window P.keep a
    simp only [norm₁,Pool.residue,Pi.sub_apply,unbiased_avg _ b,sub_zero] at h
    unfold w
    rw [Law.const_mul]
    unfold r
    linarith
  have v (x : Ω) (m : 0 < P.prob.mass x) : w x ≤ 1 := by
    have h : |P.tag x - r x| ≤ |P.tag x| + |r x| := abs_sub ..
    have z : |r x| ≤ 2 := balance_le _ _ _ a m
    unfold w
    linarith [a x m]
  have s := g.on_support d e (fun x => by unfold w; positivity) v u
  unfold mix filtered
  rw [avg_total,← Law.sub]
  refine (exp_abs _ _).trans ((P.prob.congr fun x => ?_).trans_le
    ((P.prob.const_mul 4 (fun x => w x * |f x|)).trans_le
      (mul_le_mul_of_nonneg_left s (by norm_num))))
  rw [← sub_mul,abs_mul]
  unfold w r
  ring

theorem restricted_mix (a : P.Bounded) {f : Ω → ℝ} {C : ℝ} (g : SmallOn P.prob δ C f)
    (d : 0 < δ) (e : δ ≤ 1) (Y : Ω → Prop) (j : P.prob.prob Y ≤ δ^8) :
    P.prob.E (fun x => ind (Y x) * |P.mix f x|) ≤ 2*C := by
  let z x := ind (Y x)
  let w := Pool.avg P.prob P.window z
  have u : P.prob.E w ≤ δ^8 := (avg_total ..).trans_le j
  have v (x) (m : 0 < P.prob.mass x) : w x ≤ 1 :=
    (avg_mono P.prob P.window x (f := z) (g := fun _ => 1) fun y _ _ =>
      (ind_mem _).2).trans_eq (avg_unit _ _ m 1)
  have h := g.on_support d e (fun x => P.avg_nonneg (fun _ => (ind_mem _).1) x) v u
  let F x := |balance P.prob P.window P.keep P.tag x * f x|
  refine le_trans (b := P.prob.E fun x => z x * Pool.avg P.prob P.window F x)
    (P.prob.mono fun x => mul_le_mul_of_nonneg_left (avg_abs ..) (ind_mem _).1) ?_
  rw [avg_transfer]
  refine le_trans (b := P.prob.E fun x => 2*(w x*|f x|)) (P.prob.mono_on fun x m => ?_) ?_
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by
      rw [show F x = _ from abs_mul ..]
      exact mul_le_mul_of_nonneg_right (balance_le _ _ _ a m) (abs_nonneg _))
      (P.avg_nonneg (fun _ => (ind_mem _).1) x)
  rw [Law.const_mul]
  exact mul_le_mul_of_nonneg_left h zero_le_two

theorem signed_control (a : P.Bounded) (b : Unbiased P.prob P.tag P.window)
    {f F : Ω → ℝ} {C : ℝ} (g : SmallOn P.prob δ C f) (d : 0 < δ) (e : δ ≤ 1)
    (j : P.prob.prob (fun x => ¬P.keep x) ≤ δ^8) (Y : Ω → Prop) (k : P.prob.prob Y ≤ δ^8)
    (p : ∀ x, 0 ≤ F x) (u : ∀ x, ¬Y x → |P.mix f x| ≤ F x) :
    |P.prob.E (fun x => P.tag x * f x)| ≤ 6*C + P.prob.E F := by
  have v := restricted_mix a g d e Y k
  have w := cost_pass a b g d e j
  have h : P.prob.E (fun x => |P.mix f x|) ≤
      P.prob.E (fun x => ind (Y x) * |P.mix f x|) + P.prob.E F := by
    rw [← Law.add]
    refine P.prob.mono fun x => ?_
    by_cases r : Y x
    · rw [ind_true r,one_mul]; exact le_add_of_nonneg_right (p x)
    rw [ind_false r,zero_mul,zero_add]
    exact u x r
  have c := (exp_abs P.prob (P.mix f)).trans h
  have t := abs_sub_le (P.prob.E (fun x => P.tag x * f x)) (P.prob.E (P.mix f)) 0
  rw [sub_zero,sub_zero] at t
  linarith

end Panel
end Gap.Sync

end PD3
