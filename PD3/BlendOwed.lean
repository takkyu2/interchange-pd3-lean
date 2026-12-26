module

public import PD3.BlendFee
public import PD3.BlendTicket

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
set_option synthInstance.maxSize 1024
theorem Uses.dual_site_mix (u : P.Uses D R ω l x) (ι α : Fin 3) (z v : Vec) :
    P.mix (P.blendFee true ι α z v) ω =
      ∑ j : Button s m, P.mix (P.dualTicket ι α (byButton v j) z) ω := by
  rw [← P.mix_sum univ (fun j : Button s m => P.dualTicket ι α (byButton v j) z)]
  refine P.mix_eq fun y _ g => ?_
  have t : Pool.usable P.setup (P.src y).2.1 (moveRoot v (P.src y).2.2).1 := (u.1 y g).1.1
  simp only [blendFee,↓reduceIte,dualScore,ite_eq_left t]
  rfl

theorem Uses.blank_site_mix (u : P.Uses D R ω l x) (a : P.Wide)
    (h : ∀ j : Button s m, (byButton v j).inside R) (ι α : Fin 3) (z : Vec) :
    P.mix (P.blendFee false ι α z v) ω = 0 := by
  have q (j : Button s m) := u.empty_mix a (h j) ι
  refine Eq.trans (P.mix_eq (g := fun y => ∑ j, P.emptyTicket ι (byButton v j) y) ?_) ?_
  · intro y _ g
    have t : Pool.usable P.setup (P.src y).2.1 (moveRoot v (P.src y).2.2).1 := (u.1 y g).1.1
    simp only [blendFee,Bool.false_eq_true,↓reduceIte,blankScore,ite_eq_left t]
    rfl
  rw [mix_sum]
  exact sum_eq_zero fun j _ => q j

theorem Ours.dual_site_bound (u : P.Ours D R ω) (a : P.Wide) (near : P.Near R)
    (h : ∀ j : Button s m, (byButton v j).inside R) (ι α : Fin 3) (z : Vec) {d : ℝ}
    (q : 0 ≤ d) (p : ∀ j : Button s m, Low P.setup (P.src ω).2.2 (byButton v j)
      (P.render α ω (P.src ω).2.2) (P.target α z ω) d) :
    |P.mix (P.blendFee true ι α z v) ω + 2 * P.fluxAt ι v ω * P.discrepancy α z ω| ≤
      loadAt (P.src ω).2.2 v * (16*d) := by
  unfold Ours at u
  let x := (P.src ω).2.2
  let T := sample P.setup x.1
  let f j := P.mix (P.dualTicket ι α (byButton v j) z) ω +
    2 * flow T (direction ι) ((byButton v j).idAt x) * P.discrepancy α z ω
  have e : P.fluxAt ι v ω = ∑ j, flow T (direction ι) ((byButton v j).idAt x) := by
    have w : Pool.usable P.setup (P.src ω).2.1 (moveRoot v (P.src ω).2.2).1 := u.2.1.1
    rw [fluxAt, liveFlow,ite_eq_left w,← pin_flow w]
    rfl
  rw [u.dual_site_mix,e,mul_sum,sum_mul,← sum_add_distrib]
  have y : |∑ j, f j| ≤ loadAt x v * (16*d) + ∑ _ : Button s m, (0:ℝ) := by
    refine active_sum (moveRoot v x) f (fun _ => 0) (by positivity) (fun _ => le_rfl) ?_ ?_
    · intro j g
      have t : (byButton v j).bit (P.src ω).2.2 ≠ true := g
      unfold f T x
      rw [u.dualTicket_idle a (h j) t,idle_flow _ _ (sample_thin (a ω) u.2.1.1) t,
        mul_zero,zero_mul,add_zero]
    intro j
    rw [add_zero]
    exact u.read_dual a near (a ω) (h j) ι α z q (p j)
  rw [sum_const_zero,add_zero] at y
  exact y

theorem Ours.dual_near_bound (u : P.Ours D R ω) (a : P.Wide) (near : P.Near R)
    (e : Close (B/2) 0 z) (s₀ : B+1 ≤ R) (m₀ : 2*reachBox P.setup (M+1) K ≤ B)
    (j : Neighbors (M+1) (short P.setup (P.src ω).2.1 K) (moveRoot z (P.src ω).2.2))
    (ι α : Fin 3) (h : Close M z v) :
    |P.mix (P.blendFee true ι α z v) ω + 2 * P.fluxAt ι v ω * P.discrepancy α z ω| ≤
      loadAt (P.src ω).2.2 v * (16*(P.subtotal α B (reachBox P.setup (M+1) K) z ω /
        P.setup.p)) := by
  have p := (sample_thin (a ω) (show Pool.usable P.setup (P.src ω).2.1 (P.src ω).2.2.1 from
    u.2.1.1)).positive
  have t (b : Button s m) (r) : Close (M+1) z ((byButton v b).pos r) :=
    h.tri ((byButton v b).between false r)
  refine u.dual_site_bound a near (fun b r => e.extend (t b r) (by unfold reachBox at m₀; omega)) ι α z
    (div_nonneg (subtotal_nn ..) p.le) ?_
  · intro b r i w
    exact deviation u (a ω) e s₀ m₀ j α (t b r) i w
end Panel
end Gap.Sync

end PD3
