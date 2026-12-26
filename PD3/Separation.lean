module

public import PD3.Slit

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


variable {b : ℝ} {x y : I × X} {d : ℕ}

def remote (G : Ground X) (N : ℕ) (T : Finset X) (x : X) :=
  ∀ y ∈ T, N ≤ 16*G.dist y x

def spaced (G : Ground X) (N : ℕ) (T U : Finset X) :=
  ∀ y ∈ T, ∀ z ∈ U, N ≤ 8*G.dist y z

omit [DecidableEq X] in
theorem spaced.or (C : Chart 3 N G) {T U : Finset X} (w : spaced G N T U) (x : X) :
    remote G N T x ∨ remote G N U x := by
  by_contra! h
  unfold remote at h
  push Not at h
  obtain ⟨⟨y,e,f⟩,⟨z,g,i⟩⟩ := h
  have b := C.triangle (le_refl (G.dist y x)) (le_refl (G.dist x z))
  rw [C.symm x z] at b
  have := w _ e _ g
  omega

variable {T U : Finset X}
include a v

theorem remote_thin (m : Moving.Top N t) (p : fixedPin D C B J R q l)
    (b : remote G N T x.2) :
    thinAt D.bare D.p D.cut D.base (D.slit h T) (rate N)
      (16*greenCost B j R r t K low / N) x := by
  have n : 0 < N := (Nat.zero_le _).trans_lt m.1
  constructor
  · intro hx
    have := b _ ((D.in_slit T x).mp hx).1
    rw [G.self] at this
    omega
  intro z e
  have w : (N:ℝ) ≤ 16*((G.dist z.2 x.2:ℝ)+1) := by
    have d := b _ ((D.in_slit T z).mp e).1
    exact_mod_cast (show N ≤ 16*(G.dist z.2 x.2+1) by omega)
  rw [le_div_iff₀' (by positivity : (0:ℝ)<N)]
  refine (mul_le_mul_of_nonneg_right w
    (Damped.nonneg (D.bare_grounded v.active) (rate_nonneg N) _ _ _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.decay v m p z x) (by norm_num)

theorem short_bare (m : Moving.Top N t) (p : fixedPin D C B J R q l)
    (b : spaced G N T U) {f : I → ℝ} (d : D.primitive T f) (e : D.primitive U f) :
    let g := mask D.unmarked (GateCharge.spatial D.C₀ f)
    traceWith D.bare D.p g (kernel D.bare D.p D.cut D.base (rate N)) ^ 2 ≤
      energy D.bare D.p D.cut g *
        (16*(16*greenCost B j R r t K low / N)^2*
         carrying D.cut D.base D.unmarked (D.slit h T) (D.slit h U) (rate N)*
         (entropyBound (D.slit h T)+entropyBound (D.slit h U))) :=
  short_trace (D.bare_grounded v.active) (rate_nonneg N) subset_union_right
    (fun w _ _ e => D.bare_closed w e)
    (fun x => (b.or C x.2).imp (a.remote_thin v m p) (a.remote_thin v m p))
    (v.masked_exact d) (v.masked_exact e)

end Layout
end Probe
end Gap

end PD3
