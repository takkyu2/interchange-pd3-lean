module

public import PD3.MatchReach
public import PD3.MatchSubtotal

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

theorem coin_min (p : ℝ) (h : 0 < p) (q : p ≤ 1/2) (b : Bool) :
    p ≤ (Law.coin p).mass b := by
  cases b
  · rw [Law.coin_false h.le (by linarith)]; linarith
  exact (Law.coin_true h.le (by linarith)).ge

def Fold (P : Panel Ω s m) (α : Fin 3) (B M : ℕ) (z : Vec) (ω : Ω) (f : ℝ → ℝ) :=
  ∀ j : Label B s m, Close M z (mark j).origin → ∀ b,
    f (P.mixed α j b ω + P.pre α j ω) = f (P.pre α j ω)

theorem contracted (P : Panel Ω s m) (α : Fin 3) (B M : ℕ) (z : Vec) (ω : Ω)
    (h : 0 < P.setup.p) (q : P.setup.p ≤ 1/2)
    (a b : ℝ) (g : ∀ f, P.Fold α B M z ω f → f a = f b) :
    |a-b| ≤ P.subtotal α B M z ω / P.setup.p := by
  let U := univ.filter fun y : Label B s m × Bool => Close M z (mark y.1).origin
  let r := fun y : Label B s m × Bool => P.pre α y.1 ω
  let l := fun y : Label B s m × Bool => P.mixed α y.1 y.2 ω + r y
  refine (identify l r U a b (fun f w => g f fun j v c => w (j,c)
    (mem_filter.mpr ⟨mem_univ _,v⟩))).trans ?_
  unfold U
  rw [le_div_iff₀' h,sum_filter,Fintype.sum_prod_type,subtotal,mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases v : Close M z (mark j).origin
  · simp only [ite_eq_left v,l,add_sub_cancel_right,ind_true v,one_mul,mul_sum]
    exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (coin_min _ h q b) (abs_nonneg _)
  simp only [ite_eq_right v,sum_const_zero,mul_zero,ind_false v,zero_mul,le_refl]

variable {f : ℝ → ℝ}

theorem Fold.active (g : P.Fold α B M z ω f)
    (h : P.Uses D R ω (P.src ω).2.1 (P.src ω).2.2)
    (b₀ : B+1 ≤ R) (k : Key s m) (v : Close M z k.origin)
    (e : Close B 0 k.origin) (a : k.bit (P.src ω).2.2 = true) (r b : Bool) :
    let x := (P.src ω).2.2
    f (P.render α ω x (k.finish P.setup x r b)) =
      f (P.render α ω x (k.start x r)) := by
  obtain ⟨j,rfl,rfl⟩ := label_of k e r
  have m := g j v b
  rw [mixed_render h α j b b₀ a,pre] at m
  rw [sub_add_cancel] at m
  exact m

theorem Fold.at_site (g : P.Fold α B (M+1) z ω f)
    (h : P.Uses D R ω (P.src ω).2.1 (P.src ω).2.2)
    (d : Close (B/2) 0 z) (b₀ : B+1 ≤ R) (b₁ : 2*(M+1) ≤ B)
    (v : Vec) (q : Close M z v) :
    let x := (P.src ω).2.2
    ConstantAt (sample P.setup x.1) (f ∘ P.render α ω x) (place x v) := by
  intro x i b w
  by_cases a : touchAt x v i = true
  · obtain ⟨k,r,rfl,rfl,t⟩ := Key.from_touch a
    have e : Close (M+1) z k.origin := q.tri (k.between r false)
    exact g.active h b₀ k e (d.extend e (by omega)) t r b
  exact congrArg f (h.quiet_render (d.extend q (by omega)) α a b w)

theorem Fold.support (g : P.Fold α B (M+1) z ω f)
    (h : P.Uses D R ω (P.src ω).2.1 (P.src ω).2.2)
    (d : Close (B/2) 0 z) (b₀ : B+1 ≤ R) (b₁ : 2*(M+1) ≤ B) :
    let x := (P.src ω).2.2
    supportAt P.setup (moveRoot z x) M (f ∘ P.render α ω x) := by
  intro x y hy
  let u := offset (place x z) y
  have t : Close M 0 u := (offset_bound _ _).mono hy
  have e : Close M z (u+z) := by simpa only [zero_add] using t.translate z
  have m := g.at_site h d b₀ b₁ _ e
  have a : place x (u+z) = y := by
    rw [place,← at_add]
    exact place_offset (moveRoot z x) y
  rw [← a]
  exact m

end Panel
end Gap.Sync

end PD3
