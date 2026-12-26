module

public import PD3.MatchTeam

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

def focus (P : Panel Ω s m) (j : Label B s m) (ω : Ω) :=
  (mark j).bit (P.src ω).2.2 = true

def change (P : Panel Ω s m) (α : Fin 3) (j : Label B s m) (b : Bool) (ω : Ω) :=
  ind (P.focus j ω) *
    P.changeAt α (mark j) j.2 b ω

def mixed (P : Panel Ω s m) (α : Fin 3) (j : Label B s m) (b : Bool) :=
  P.mix (P.change α j b)

theorem focus_local (P : Panel Ω s m) (j : Label B s m) (h : B+1 ≤ P.width) :
    Refines P.window (P.focus j) := by
  intro y x e
  exact congrArg (· = true) ((mark j).seen (x := (P.src y).2.2) (y := (P.src x).2.2)
    e (mark_inside j) h).1

theorem mixed_eq (P : Panel Ω s m) (α : Fin 3) (j : Label B s m) (b : Bool)
    (ω : Ω) (h : B+1 ≤ P.width) (g : P.focus j ω) :
    P.mixed α j b ω = P.mix (P.changeAt α (mark j) j.2 b) ω := by
  refine P.mix_eq fun y e _ => ?_
  rw [change,ind_true (show P.focus j y from (P.focus_local j h e).symm ▸ g),one_mul]

theorem mixed_out (P : Panel Ω s m) (α : Fin 3) (j : Label B s m) (b : Bool)
    (ω : Ω) (h : B+1 ≤ P.width) (g : ¬P.focus j ω) :
    P.mixed α j b ω = 0 := by
  refine Eq.trans (P.mix_eq (g := fun _ => 0) ?_) (P.mix_const _ ω)
  intro y e _
  have a : ¬P.focus j y := by rw [P.focus_local j h e]; exact g
  rw [change,ind_false a,zero_mul]

theorem mixed_square (P : Panel Ω s m) (g : P.Bounded) (p : 0 < P.prob.mass ω)
    (α : Fin 3) (j : Label B s m) :
    (Law.coin P.setup.p).E (fun b => (P.mixed α j b ω)^2) ≤
      4 * P.budget α j ω := by
  refine (P.mean_mix_sq g p _ (P.change α j)).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine avg_mono _ _ _ fun y _ _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (ind_mem _).1
  by_cases w : P.focus j y
  · simp only [change,ind_true w,one_mul,changeAt,tally,address,
      vertex_hit _ _ _ (show (mark j).bit (P.src y).2.2 = true from w)]
    exact le_add_of_nonneg_left zero_le_one
  simp only [change,ind_false w,zero_mul,zero_pow (by decide : 2 ≠ 0),Law.const]
  exact tally_nonneg ..

theorem focus_source (P : Panel Ω s m) (D : Depth) (H : ℕ) (h : P.ClearFor D H)
    (g : P.keep ω) :
    P.Uses D H ω (P.src ω).2.1 (P.src ω).2.2 :=
  ⟨h.1,(h.1 ω g).1,h.2.1,h.2.2.1,(h.1 ω g).2,rfl⟩

theorem mixed_render (u : P.Uses D R ω (P.src ω).2.1 (P.src ω).2.2)
    (α : Fin 3) (j : Label B s m) (b : Bool) (h : B+1 ≤ R) (g : P.focus j ω) :
    let x := (P.src ω).2.2
    P.mixed α j b ω =
      P.render α ω x ((mark j).finish P.setup x j.2 b) - P.render α ω x (address x j) := by
  rw [mixed_eq _ _ _ _ _ (h.trans (Nat.le_of_succ_le u.large)) g]
  exact (u.change_render (fun r => (mark_inside j r).mono h) g α j.2 b).symm

end Panel
end Gap.Sync

end PD3
