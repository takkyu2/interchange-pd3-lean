module

public import PD3.ResolRestore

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


open Current.Resol

variable {C : Chart 3 N G} {q : ℝ} {s : X → X} {f : I → ℝ}
  {T t τ d k : ℕ} {good : (I → Bool) → Prop}

open Layout
variable {w : I → Bool}

def returnSum (good : (I → Bool) → Prop) (G : Ground X) (T : ℕ) (f : I → ℝ) (Q : ℝ)
    (u : X → ℝ) (w : I → Bool) :=
  ∑ x, (D.wired w).returnCost good f (Tent.weight G T x) Q (u x)

def shortSum (good : (I → Bool) → Prop) (G : Ground X) (T : ℕ) (f : I → ℝ)
    (h : I → Bool) (k : ℕ) (u : X → ℝ) (w : I → Bool) :=
  ∑ x, ((D.wired w).shortField h k f (Tent.weight G T x) good - u x)^2


namespace Window
variable {D} (C : Chart 3 N G) (v : D.Window G l h K low)
  (a : proper N B J j R r q)
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d)
  (y : D.Axial G N f) (e : 16*T ≤ N) (j₀ : T ≤ 2^t) (i : d ≤ T) (p : d^2 ≤ N)
  (c : 2^k ≤ d)

include v a b top endp line y e j₀ i p c

theorem intact_sum (u : X → ℝ) (z : 0 < (joint D.p).mass w)
    (m : intact h (D.openCloud C B J R r q l) w) :
    D.returnSum (D.openCloud C B J R r q l) G T f (ceiling B j R r t K low) u w ≤
    restored N B j R r t τ K low / 2^k *
      (vol X + D.totalModes G f τ w + D.largeMode f w/d) +
      6*D.shortSum (D.openCloud C B J R r q l) G T f h k u w := by
  obtain ⟨_,g⟩ := m.1.layout a
  have h₀ := sum_le_sum (s := univ) (fun x _ =>
    g.trusted_one (v.wired z) b top line e j₀ i x k m (u x))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h₀
  exact h₀.trans (add_le_add (g.restore_main (v.wired z) b top endp line e i p c y) le_rfl)


theorem broken_sum (u : X → ℝ) (z : 0 < (joint D.p).mass w) :
    D.returnSum (D.openCloud C B J R r q l) G T f (ceiling B j R r t K low) u w ≤
    restored N B j R r t τ K low / 2^k *
      (vol X + D.totalModes G f τ w + D.largeMode f w/d) +
      vol X * restoreFee (vol X) K (ceiling B j R r t K low) := by
  let good := D.openCloud C B J R r q l
  let Q := ceiling B j R r t K low
  let Z := fun x => excluded D.C₀.wiring D.p D.P good (D.test f (Tent.weight G T x)) w
  have dp : 0 < T := (show 0 < 2^k by positivity).trans_le (c.trans i)
  have m (x : X) : |Z x| ≤ K * vol X :=
    (excluded_abs ..).trans ((lost_mass ..).trans ((v.wired z).mass_cap b.1 _ (tent_unit G dp x)))
  by_cases j₁ : Accept D.C₀.wiring D.p D.P good (dead (D.C₀.wiring.perm w) D.P) w
  · obtain ⟨w',p',c',s'⟩ := j₁.witness
    obtain ⟨_,g⟩ := openCloud.layout a c'
    have t₁ (x : X) :
        (D.wired w).returnCost good f (Tent.weight G T x) Q (u x) ≤
          longPrice B j R r t K low * (D.wired w').testCost f (Tent.weight G T x) +
            restoreFee (vol X) K Q := by
      change chargeCost D.C₀.wiring D.p D.P good (D.test f (Tent.weight G T x)) w +
        (predictor D.C₀.wiring D.p D.P good (D.test f (Tent.weight G T x)) w - _)^2 ≤ _
      simp only [chargeCost,predictor,refFlow,selected,ind_true j₁,one_mul,
        ← s'.energy (D.test f (Tent.weight G T x)) D.p,← s'.trace (D.test f (Tent.weight G T x)) D.p]
      exact g.rough_one (v.wired p') b top line e j₀ i x (m x) (u x)
    have h₀ := sum_le_sum (s := univ) (fun x _ => t₁ x)
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at h₀
    obtain ⟨d₁,d₂⟩ := D.same_modes G f τ s'
    rw [← d₁,← d₂]
    have := ceiling_nonneg B j R r t v.bound low
    exact h₀.trans (add_le_add ((le_add_of_nonneg_right
      (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => abs_nonneg _)))).trans
      (g.restore_main (v.wired p') b top endp line e i p c y)) le_rfl)
  have t₂ (x : X) : (D.wired w).returnCost good f (Tent.weight G T x) Q (u x) ≤
      restoreFee (vol X) K Q := by
    change chargeCost D.C₀.wiring D.p D.P good (D.test f (Tent.weight G T x)) w +
      (predictor D.C₀.wiring D.p D.P good (D.test f (Tent.weight G T x)) w - _)^2 ≤ _
    simp only [chargeCost,predictor,refFlow,selected,ind_false j₁,zero_mul,zero_add,add_zero]
    exact rejected (ceiling_nonneg B j R r t v.bound low) (m x) (u x)
  have h₀ := sum_le_sum (s := univ) (fun x _ => t₂ x)
  rw [sum_const,card_univ,nsmul_eq_mul] at h₀
  have := restore_nn N B j R r t τ v.bound low
  have := D.totalModes_nonneg G f τ w
  have := D.largeMode_nonneg f w
  exact h₀.trans (le_add_of_nonneg_left (by unfold vol; positivity))


end Window
end Probe
end Gap

end PD3
