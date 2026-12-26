module

public import PD3.TagTest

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
variable {δ β σ τ a : ℝ} {ok : Both n t s m → Prop} {tag : Both n t s m → ℝ}
theorem tag_pass (a : P.Bounded) (b : norm₁ P.prob (avg P.prob P.window P.tag) ≤ 2*δ^8)
    {f : Ω → ℝ} {C : ℝ} (g : SmallOn P.prob δ C f) (d : 0 < δ) (e : δ ≤ 1)
    (j : P.prob.prob (fun x => ¬P.keep x) ≤ δ^8) :
    |P.prob.E (fun x => P.tag x * f x) - P.prob.E (P.mix f)| ≤ 6*C := by
  let r := balance P.prob P.window P.keep P.tag
  let w x := (1/6:ℝ)*|P.tag x - r x|
  have u : P.prob.E w ≤ δ^8 := by
    have h := balance_near P.prob P.window P.keep a
    have y := norm_sub P.prob (P.tag - balance P.prob P.window P.keep P.tag)
      (avg P.prob P.window P.tag)
    have eq : (fun x => (P.tag - balance P.prob P.window P.keep P.tag) x -
        avg P.prob P.window P.tag x) = Pool.residue P.prob P.window P.tag -
          balance P.prob P.window P.keep P.tag := by
      funext x
      simp only [Pool.residue,Pi.sub_apply]
      ring
    rw [eq] at y
    have z := y.trans (add_le_add h b)
    simp only [norm₁,Pi.sub_apply] at z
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
    ((P.prob.const_mul 6 (fun x => w x * |f x|)).trans_le
      (mul_le_mul_of_nonneg_left s (by norm_num))))
  rw [← sub_mul,abs_mul]
  unfold w r
  ring

theorem tag_control (a : P.Bounded) (b : norm₁ P.prob (avg P.prob P.window P.tag) ≤ 2*δ^8)
    {f F : Ω → ℝ} {C : ℝ} (g : SmallOn P.prob δ C f) (d : 0 < δ) (e : δ ≤ 1)
    (j : P.prob.prob (fun x => ¬P.keep x) ≤ δ^8) (Y : Ω → Prop) (k : P.prob.prob Y ≤ δ^8)
    (p : ∀ x, 0 ≤ F x) (u : ∀ x, ¬Y x → |P.mix f x| ≤ F x) :
    |P.prob.E (fun x => P.tag x * f x)| ≤ 8*C + P.prob.E F := by
  have v := restricted_mix a g d e Y k
  have w := tag_pass a b g d e j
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
