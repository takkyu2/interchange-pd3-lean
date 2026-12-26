module

public import PD3.TestRow

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (u : I × X → ℝ) {z : I × X}


variable {t : ℕ}


variable {f : I → ℝ} {k T : ℕ} {x : X} {w : I → Bool}

include a v

theorem green_nonneg (m : Moving.Top N t) (p : fixedPin D C B J R q l) :
    0 ≤ greenCost B j R r t K low := by
  have e : 0 ≤ D.damp (rate N) D.y D.y :=
    Damped.nonneg (D.bare_grounded v.active) (rate_nonneg N) _ _ _
  exact (mul_nonneg (by positivity) e).trans (a.decay v m p D.y D.y)

omit a in
theorem layer_trace (C : Chart 3 N G) (b : D.Sectioned G N f) (x : X) (d : 16*k < N) :
    let g := D.test f (Tent.layer G k x)
    traceWith D.bare D.p g (kernel D.bare D.p D.cut D.base (rate N)) =
    traceWith D.bare D.p g (dropAt D.bare D.p D.cut D.base
      (D.slit h (rim G x k)) (rate N)) := by
  have q := exact_trace ((D.bare_grounded v.active).enlarge subset_union_left)
    (rate_nonneg N) D.base (v.slit_exact (b.local_cut C v.edges x d))
  dsimp only [test]
  simp only [traceWith,dropAt,mul_sub,sum_sub_distrib,Law.sub] at *
  rw [q,sub_zero]

theorem rim_drop (m : Moving.Top N t) (p : fixedPin D C B J R q l)
    (x : X) (z y : I × X)
    (b : (D.C.edge z.1).Touch z.2) (d : G.dist x (D.C.edge z.1).x ≤ k) :
    |dropAt D.bare D.p D.cut D.base (D.slit h (rim G x k)) (rate N) y z| ≤
      2*greenCost B j R r t K low * Tent.margin k (G.dist x (D.C.edge z.1).x) := by
  have g := D.bare_grounded v.active
  have e := rate_nonneg N
  have l := a.green_nonneg v m p
  have u₀ : 0 ≤ dropAt D.bare D.p D.cut D.base (D.slit h (rim G x k)) (rate N) y z :=
    sub_nonneg.mpr (kernel_mono g e D.base subset_union_left y z)
  rw [abs_of_nonneg u₀,
    Tent.margin,ite_eq_left d,mul_one_div]
  apply drop_bound g e _ (by positivity)
  intro w hw
  have c := ((in_rim ..).mp ((D.in_slit _ _).mp hw).1).1
  have t₀ : G.dist x z.2 ≤ G.dist x (D.C.edge z.1).x+1 := by
    rcases b with j|j
    · rw [j]; omega
    rw [j]
    exact (G.step x _ (v.edges z.1)).2
  have u := C.triangle t₀ (show G.dist z.2 w.2 ≤ G.dist w.2 z.2 from (C.symm ..).le)
  have h : (↑(k-G.dist x (D.C.edge z.1).x):ℝ)+1 ≤ 2*((G.dist w.2 z.2:ℝ)+1) := by
    exact_mod_cast (show k-G.dist x (D.C.edge z.1).x+1 ≤ 2*(G.dist w.2 z.2+1) by omega)
  rw [le_div_iff₀' (by positivity)]
  refine (mul_le_mul_of_nonneg_right h (Damped.nonneg g e _ _ _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.decay v m p w z) (by norm_num)

end Layout
end Probe
end Gap

end PD3
