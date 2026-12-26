module

public import PD3.BlendBlur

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

variable {k : ℕ} {C j a η : ℝ} {tag : Both n t s m → ℝ}
def dualCost (P : Panel Ω s m) (ι α : Fin 3) (B h k K : ℕ) (C : ℝ) (z : Vec) (x : Ω) :=
  let M := aperture P.setup k
  (16*C / P.setup.p) * P.subtotal α B (reachBox P.setup (spanAt h+1) K) z x +
  2*(2*(M:ℝ)+2) * (|P.lowFlow ι h z x| * Pool.avg P.prob P.window (P.spreads α z M) x)

theorem dualCost_nn (P : Panel Ω s m) (ι α : Fin 3) (B h k K : ℕ)
    (p : 0 < P.setup.p) (c : 0 < C) (z : Vec) (x : Ω) :
    0 ≤ P.dualCost ι α B h k K C z x := by
  exact add_nonneg (mul_nonneg (by positivity) (subtotal_nn ..))
    (mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (P.avg_nonneg (fun _ => spreads_nn ..) x)))

theorem dualCost_bound (w : P.Wide) (y : P.ClearFor D R) (g : P.Near R)
    (e : Close (B/2) 0 z) (s₀ : B+1 ≤ R)
    (m₀ : 2*reachBox P.setup (spanAt h+1) K ≤ B)
    (j : B/2+aperture P.setup k ≤ R) (ι α : Fin 3) (a : P.included z h k K C ω) :
    |P.mix (P.blendSmooth true ι α h z) ω| ≤ P.dualCost ι α B h k K C z ω := by
  have u : P.Ours D R ω := P.focus_source _ _ y a.1
  have p := (sample_thin (w ω) u.2.1.1).positive
  have b : 0 < P.setup.B := lt_of_lt_of_le (by decide) (w ω).1.base
  have d := (reference_info (w ω) u.2.1 z).2
  have z₀ := a.2.1 u.2.1.1
  have f := target_cost w y g a.1 e j (d.trans (Nat.add_le_add_right
    (Canopy.width_mono b _ (Nat.succ_le_succ z₀)) 16)) α
  have t := u.dual_blur w g e s₀ m₀ a.2.2.1 ι α
  have nn := subtotal_nn P α B (reachBox P.setup (spanAt h+1) K) z ω
  have r := t.trans (mul_le_mul_of_nonneg_right a.2.2.2 (by positivity))
  let S := 2*P.lowFlow ι h z ω * P.discrepancy α z ω
  have i := abs_sub_le (P.mix (P.blendSmooth true ι α h z) ω) (-S) 0
  rw [sub_zero,sub_zero,abs_neg,sub_neg_eq_add] at i
  dsimp only [dualCost]
  refine i.trans (add_le_add (r.trans_eq (by ring)) ?_)
  unfold S
  rw [abs_mul,abs_mul,abs_of_nonneg zero_le_two]
  exact (mul_le_mul_of_nonneg_left f (by positivity :
    0 ≤ 2*|P.lowFlow ι h z ω|)).trans_eq (by ring)

theorem tilt_dual (r : Accurate A β ρ ε h l) (b : Accurate A β σ ε h L)
    {ι α : Fin 3} (d : 0 < η) (f : η ≤ 1) (g : ε/2^(2*h) ≤ η^10) (c : 0 < C)
    (x : (tilt tag A ρ σ l L H ok).prob.E
      ((tilt tag A ρ σ l L H ok).subtotal α B (reachBox A (spanAt h+1) K) z) ≤
      27 * volume (reachBox A (spanAt h+1) K) * (a * price A s β)) (k : ℕ) :
    let P := tilt tag A ρ σ l L H ok
    P.prob.E (P.dualCost ι α B h k K C z) ≤
      a * chargeBound A s β h K C + η * flowBound A s β k := by
  intro P
  have hp := r.1.1.2.2.2.2.2.2.2.2.1
  let M := aperture A k
  unfold dualCost
  rw [Law.add,Law.const_mul,Law.const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ 16*C/A.p))
    (mul_le_mul_of_nonneg_left (dual_spreads r b ok H ι α z M d f g)
      (by positivity : 0 ≤ 2*(2*(M:ℝ)+2)))).trans_eq ?_
  dsimp only [M,chargeBound,flowBound]
  ring

theorem tilt_blend (r : Accurate A β ρ ε h l) (b : Accurate A β σ ε h L)
    (p : Precision A s h k K j C a δ η ε) (v : threshold A h k K ≤ R)
    (w : norm₁ (pooled n t s ρ σ A.p m) (avg (pooled n t s ρ σ A.p m)
      (view walk rawAt H) tag) ≤ a^4)
    (u : (tilt tag A ρ σ l L H ok).Agree D R 0 a β α)
    (a₀ : 0 < a) (b₀ : 0 ≤ β) (c₀ : Bool) (ι : Fin 3) :
    let P := tilt tag A ρ σ l L H ok
    ∃ z : Vec, |P.prob.E (fun x => P.tag x * P.blendSmooth c₀ ι α h z x)| ≤
      2*feeBudget A s β h k K C a δ η := by
  intro P
  obtain ⟨hp,d,e,y,m₁,j₀,c,hη,miss,tiny⟩ := p
  obtain ⟨_,_,clear,near,loss,eff⟩ := u
  have z₃ : norm₁ P.prob (avg P.prob P.window P.tag) ≤ 2*δ^8 := by
    change norm₁ (pooled n t s ρ σ A.p m) (avg (pooled n t s ρ σ A.p m)
      (team A ρ σ l L H ok).window tag) ≤ _
    rw [team_window]
    exact w.trans (by linarith only [tiny])
  have pv := price_pos A s b₀
  obtain ⟨z,z₀,z₁⟩ := P.low_subtotal α (R/8) (reachBox A (spanAt h+1) K)
    (d := a * price A s β) (by positivity) eff
  have exc : P.prob.prob (fun x => ¬P.included z h k K C x) ≤ δ^8 :=
    (exclusion r.1 b.1 ok H h k K z c j₀).trans ((add_le_add loss le_rfl).trans miss)
  have t₀ := tag_control clear.2.2.2 z₃ (scarce_blendSmooth r.1 b.1 ok H c₀ ι α h z δ) d e
    (loss.trans tiny) _ exc (P.dualCost_nn ι α (R/8) h k K hp c z)
  unfold threshold at v
  have w₁ := tilt_dual (ι := ι) (tag := tag) (α := α) (B := R/8) (K := K) (z := z)
    (ok := ok) (H := H) r b y m₁ hη c z₁ k
  have f₁ : 0 ≤ P.prob.E (P.dualCost ι α (R/8) h k K C z) :=
    P.prob.nonneg_E (P.dualCost_nn ι α (R/8) h k K hp c z)
  have f₂ := (scarce_blendSmooth r.1 b.1 ok H c₀ ι α h z δ)
  have f₃ : 0 ≤ δ * expense A s β (spanAt h) := by
    have q := f₂ (fun _ => 0) ⟨d,e,fun _ => le_rfl,fun _ => zero_le_one,by rw [Law.const];positivity⟩
    simpa only [zero_mul,Law.const] using q
  refine ⟨z,(t₀ (fun x hx => ?_)).trans ?_⟩
  swap
  · dsimp only at w₁
    unfold feeBudget
    linarith only [w₁,f₁,f₃]
  have w₀ : P.Wide := team_wide (ok := ok) (ρ := ρ) (σ := σ) (H := H) (A := A) r.1.1 b.1.1
  have o : 2*reachBox P.setup (spanAt h+1) K ≤ R/8 := by change 2*reachBox A _ K ≤ _; omega
  have l₀ : R/8/2 + aperture P.setup k ≤ R+3 := by change _ + aperture A k ≤ _; omega
  cases c₀
  · change |P.mix (P.blendSmooth false ι α h z) _| ≤ _
    have h₀ := P.focus_source _ _ clear (of_not_not hx).1
    rw [Ours.blank_blur h₀ w₀ z₀ (by omega) o,abs_zero]
    exact P.dualCost_nn ι α (R/8) h k K hp c z _
  exact dualCost_bound w₀ clear near z₀ (by omega) o l₀ ι α (of_not_not hx)
end Panel
end Gap.Sync

end PD3
