module

public import PD3.WindingTrace
public import PD3.ExcessTrace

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

variable {T U : Finset X}

def rimWeight (N : ℕ) (K : ℝ) := 2*N^2*K+1

theorem radius_capacity {y K : ℝ} (h : 1 ≤ y) (k : 1 ≤ K) :
    y + y^3 + 2*y^2*K + 2*y^2*K ≤ (2*y^2*K+1)^2 := by
  have z : 0 ≤ y := zero_le_one.trans h
  have q := pow_le_pow_right₀ h (show 1 ≤ 4 by decide)
  rw [pow_one] at q
  have d := pow_le_pow_right₀ h (show 3 ≤ 4 by decide)
  have e := le_mul_of_one_le_right (show 0 ≤ y^4 by positivity) (one_le_pow₀ k (n := 2))
  linarith only [q,d,e,show 0 ≤ y^4 by positivity]

include v

omit [Fintype X] [DecidableEq X] in
theorem count_pos : 1 ≤ K := by
  obtain ⟨i,_,_,w⟩ := v.complete.1 _ (v.edges D.i₀)
  refine le_trans ?_ (v.complete.2 (D.C.edge i).x)
  exact_mod_cast (show 1 ≤ Flags.count (Flags.incident D.C (D.C.edge i).x) h from
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩,w⟩⟩)

theorem all_capacity (C : Chart 3 N G) (n : 0 < N)
    (c : T.card ≤ 2*N^2) (e : U.card ≤ 2*N^2) :
    carrying D.cut D.base D.unmarked (D.slit h T) (D.slit h U) (rate N) ≤
      rimWeight N K ^ 2 := by
  have q : D.P ⊆ D.base := image_mono _ (subset_univ _)
  have p : (D.P.card:ℝ) ≤ N^3 := by
    exact_mod_cast (card_le_card q).trans_eq (D.base_count C)
  have w : rate N * D.base.card = (N:ℝ) := by
    rw [D.base_count C,rate]
    push_cast
    field_simp
  have z := Nat.cast_le (α := ℝ) |>.mpr (D.border_size (D.slit h T) (D.slit h U))
  push_cast at z
  unfold carrying
  rw [w]
  refine le_trans ?_ (radius_capacity (by exact_mod_cast n : (1:ℝ) ≤ N) (count_pos v))
  linarith only [z,p,v.face_size c,v.face_size e]

omit [Fintype X] in
theorem size_cost (n : 0 < N) (c : T.card ≤ 2*N^2) (e : U.card ≤ 2*N^2)
    (B j R r t : ℕ) :
    16*(16*greenCost B j R r t K low / N)^2*
      ((D.slit h T).card + (D.slit h U).card:ℝ)*
      (Real.log (rimWeight N K ^ 2)+1) ≤ shortCost N B j R r t K low := by
  have k := v.bound
  have g : 0 < rimWeight N K := by unfold rimWeight; positivity
  have l : 0 ≤ Real.log (rimWeight N K) :=
    Real.log_nonneg (le_add_of_nonneg_left (by positivity : 0 ≤ 2*(N:ℝ)^2*K))
  rw [Real.log_pow]
  push_cast
  have y : ((D.slit h T).card + (D.slit h U).card:ℝ) ≤ (2+4*K)*(N:ℝ)^2 := by
    linarith only [v.face_size c,v.face_size e,sq_nonneg (N:ℝ)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left y (by positivity))
    (show 2*Real.log (rimWeight N K)+1 ≤ 2*(Real.log (rimWeight N K)+1) by linarith)
    (by positivity) (by positivity)).trans_eq ?_
  unfold rimWeight shortCost
  field_simp
  ring


include a

/-- The number of external pins is unrestricted. The two sections have
area order and only their output entropy is needed. -/
theorem dense_trace (m : Moving.Top N t) (p : fixedPin D C B J R q l)
    (c : T.card ≤ 2*N^2) (e : U.card ≤ 2*N^2)
    (b : spaced G N T U) {f : I → ℝ} (d : D.primitive T f) (i : D.primitive U f) :
    traceFlow D.bare D.p D.cut (GateCharge.spatial D.C₀ f) ^ 2 ≤
      energy D.bare D.p D.cut (mask D.unmarked (GateCharge.spatial D.C₀ f)) *
        windingCost N B j R r t K low := by
  let g := mask D.unmarked (GateCharge.spatial D.C₀ f)
  have n : 0 < N := (Nat.zero_le _).trans_lt m.1
  have k := v.bound
  have q : 1 ≤ rimWeight N K ^ 2 := one_le_pow₀ (le_add_of_nonneg_left
    (by positivity : 0 ≤ 2*(N:ℝ)^2*K))
  have w := excess_trace (D.bare_grounded v.active) (rate_nonneg N) q subset_union_right
    (fun w _ _ e => D.bare_closed w e) (all_capacity v C n c e)
    (fun x => (b.or C x.2).imp (a.remote_thin v m p) (a.remote_thin v m p))
    (v.masked_exact d) (v.masked_exact i)
  have p₁ := w.trans (mul_le_mul_of_nonneg_left (size_cost v n c e B j R r t)
    (sum_nonneg fun _ _ => (joint D.p).nonneg_E fun _ => sq_nonneg _))
  have p₂ := a.trace_bound v m p g
  rw [v.trace_mask]
  change traceFlow D.bare D.p D.cut g ^ 2 ≤ energy D.bare D.p D.cut g * _
  have b₁ := sq_nonneg (traceFlow D.bare D.p D.cut g -
    2 * traceWith D.bare D.p g (kernel D.bare D.p D.cut D.base (rate N)))
  unfold windingCost
  unfold g at *
  linarith only [b₁,p₁,p₂]

end Layout
end Probe
end Gap

end PD3
