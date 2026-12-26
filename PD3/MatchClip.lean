module

public import PD3.MatchMix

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

open Harmonic (clip clip_eq)
variable {δ a : ℝ}

def pre (P : Panel Ω s m) (α : Fin 3) (j : Label B s m) (ω : Ω) :=
  let x := (P.src ω).2.2
  P.render α ω x (address x j)

def sliced (t u v : ℝ) := (clip t (v+u) - clip t u)^2

def part (P : Panel Ω s m) (α : Fin 3) (R : ℕ) (δ : ℝ)
    (j : Label B s m) (ω : Ω) :=
  (Law.coin P.setup.p).E fun b => sliced (δ*R) (P.pre α j ω) (P.mixed α j b ω)

def work (P : Panel Ω s m) (α : Fin 3) (R : ℕ) (δ : ℝ) (ω : Ω)
    (x : Root n s m) (z : Vertex n s m) :=
  let T := sample P.setup x.1
  (T.p z.1).E fun b =>
    Harmonic.edgeLoss R δ (around R x.2 z) (P.render α ω x z)
      (P.render α ω x (branch T b z))

theorem work_nn (P : Panel Ω s m) (α : Fin 3) (R : ℕ) (δ : ℝ) (ω : Ω)
    (x : Root n s m) (z : Vertex n s m) :
    0 ≤ P.work α R δ ω x z :=
  Law.nonneg_E _ fun _ => mul_nonneg (Harmonic.bump_range _).1 (sq_nonneg _)

theorem work_eq (P : Panel Ω s m) (α : Fin 3) (R : ℕ) (δ : ℝ) (ω : Ω) (x : Root n s m) :
    P.lossAt α R δ ω x = ∑ z, P.work α R δ ω x z := by
  exact sum_congr rfl fun z _ => one_bit _ z (fun y =>
    Harmonic.edgeLoss R δ (around R x.2 z) (P.render α ω x z) (P.render α ω x y))

theorem part_le (h : P.ClearFor D (R+3)) (q : P.picked ω)
    (r : 4*(B+1) ≤ R) (α : Fin 3) (δ : ℝ) (j : Label B s m) :
    let x := (P.src ω).2.2
    P.part α R δ j ω ≤ 2 * P.work α R δ ω x (address x j) := by
  let x := (P.src ω).2.2
  let T := sample P.setup x.1
  have u := P.focus_source D _ h q.1
  by_cases g : P.focus j ω
  · have w : (mark j).bit x = true := g
    have d : (tor (P.src ω).1).dist x.2 (address x j).2 ≤ B+1 :=
      place_dist x (mark_inside j j.2)
    have e := Harmonic.location_inner (by omega : 0 < R)
      ((Nat.mul_le_mul_left 4 d).trans r)
    dsimp only [part,work]
    rw [show (sample P.setup _).p (address x j).1 = _ from (mark j).rate P.setup w,
      ← Law.const_mul]
    refine Law.mono _ fun b => ?_
    rw [sliced,mixed_render u α j b (by omega) g,pre]
    rw [sub_add_cancel,Harmonic.edgeLoss,← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) e
  have t : B+1 ≤ P.width := by have := u.large; omega
  simp only [part,P.mixed_out α j _ ω t g,sliced,zero_add,sub_self,
    zero_pow (by decide : 2 ≠ 0),Law.const]
  exact mul_nonneg (by norm_num) (P.work_nn ..)

theorem part_sum (h : P.ClearFor D (R+3)) (q : P.picked ω)
    (r : 4*(B+1) ≤ R) (α : Fin 3) (δ : ℝ) :
    (∑ j : Label B s m, P.part α R δ j ω) ≤ 2 * P.award α R δ ω := by
  let x := (P.src ω).2.2
  have z := (P.focus_source D _ h q.1).size
  have e : 2*B < side (P.src ω).1 := by omega
  refine (sum_le_sum fun j _ => part_le h q r α δ j).trans ?_
  rw [← mul_sum,award,ite_eq_left q,work_eq]
  exact mul_le_mul_of_nonneg_left (sum_inject (address_inj x e)
    (P.work_nn α R δ ω x)) (by norm_num)

theorem from_slice {a t : ℝ} (p : 0 < a) (g : 2 ≤ a*t) (u v : ℝ)
    (h : 2*|u| ≤ t) :
    a*|v| ≤ a^2 * (1+v^2) + sliced t u v := by
  have n : 0 ≤ sliced t u v := sq_nonneg _
  by_cases w : 2*|v| ≤ t
  · have b : |v+u| ≤ t := (abs_add_le v u).trans (by linarith)
    rw [sliced,clip_eq b,clip_eq (by linarith [abs_nonneg u] : |u| ≤ t),add_sub_cancel_right]
    nlinarith only [sq_nonneg (a-|v|),sq_abs v,sq_nonneg (a*v),sq_nonneg a,sq_nonneg v]
  have k : 1 ≤ a*|v| := by linarith only [g,mul_le_mul_of_nonneg_left (le_of_not_ge w) p.le]
  have e := le_self_pow₀ k (by decide : 2 ≠ 0)
  rw [mul_pow,sq_abs] at e
  linarith only [e,n,sq_nonneg a]

theorem from_square (a v : ℝ) : a*|v| ≤ a^2 * (1+v^2) + 1 := by
  have w := sq_nonneg (a*|v| - 1/2)
  rw [sub_sq,mul_pow,sq_abs] at w
  linarith only [w,sq_nonneg a]

end Panel
end Gap.Sync

end PD3
