module

public import PD3.ResolUnbias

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
  {low K : ℝ}


open Current.Resol

def IncreasingAffine (F : ℝ → ℝ) := ∃ a b : ℝ, 0 ≤ b ∧ ∀ x, F x = a + b*x

namespace IncreasingAffine

variable {F U : ℝ → ℝ} (h : IncreasingAffine F) (g : IncreasingAffine U) {m : ℝ}

theorem const (a : ℝ) : IncreasingAffine fun _ => a :=
  ⟨a,0,le_rfl,fun x => by ring⟩

include h
theorem mul (c : 0 ≤ m) : IncreasingAffine fun x => m * F x := by
  obtain ⟨a,b,n,e⟩ := h
  exact ⟨m*a,m*b,mul_nonneg c n,fun x => by simp only [e]; ring⟩

theorem div (c : 0 ≤ m) : IncreasingAffine fun x => F x / m := by
  simpa only [div_eq_inv_mul] using h.mul (inv_nonneg.mpr c)

include g in
theorem add : IncreasingAffine fun x => F x + U x := by
  obtain ⟨a,b,n,e⟩ := h
  obtain ⟨u,v,k,y⟩ := g
  exact ⟨a+u,b+v,add_nonneg n k,fun x => by simp only [e,y]; ring⟩

omit [DecidableEq X] in
theorem total (f : X → ℝ) (c : ∑ x, f x ≤ vol X * m) :
    ∑ x, F (f x) ≤ vol X * F m := by
  obtain ⟨a,b,n,e⟩ := h
  simp only [e,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum,vol]
  have k := mul_le_mul_of_nonneg_left c n
  unfold vol at k
  linarith only [k]

omit [DecidableEq X] in
theorem mean (μ : Law X) (f : X → ℝ) (c : μ.E f ≤ m) :
    μ.E (fun x => F (f x)) ≤ F m := by
  obtain ⟨a,b,n,e⟩ := h
  simp only [e,Law.add,Law.const,Law.const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left c n)

omit h in
theorem rangeC (s l M δ : ℝ) (n : 0 ≤ s) : IncreasingAffine (rangeCost s l M δ) :=
  ⟨rangeCost s l M δ 0,8*s*M^2,by positivity,fun x => by unfold rangeCost; ring⟩

end IncreasingAffine

theorem increasing_brief (V K ρ γ ε : ℝ) (T r H R : ℕ) :
    IncreasingAffine (briefPrice V K ρ γ ε T r H R) := by
  unfold briefPrice tagPrice earlyPrice slopePrice screenCost
  have t : 0 ≤ rateVolume (T+H) := by unfold rateVolume; positivity
  apply IncreasingAffine.add
  · exact (IncreasingAffine.rangeC _ _ _ _ t).mul (by norm_num)
  apply IncreasingAffine.mul _ (by norm_num)
  apply IncreasingAffine.add (IncreasingAffine.const _)
  apply IncreasingAffine.mul _ (by positivity)
  apply IncreasingAffine.div _ (sq_nonneg _)
  exact ((IncreasingAffine.rangeC _ _ _ _ t).mul (by norm_num : (0:ℝ) ≤ 2)).add
    (IncreasingAffine.const _)


omit [DecidableEq X] in
theorem mass_in_balls (C : Chart 3 N G) (R : ℕ) (f : X → ℝ) (n : ∀ x, 0 ≤ f x) :
    (∑ x, ∑ y ∈ ball G x R, f y) ≤ rateVolume R * ∑ x, f x := by
  unfold ball
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y _ => ?_
  simp_rw [fun x => C.symm x y]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (count_ball C y R) (n _)

variable {q γ ε : ℝ} {l : List I} {O k T : ℕ}

def lost (G : Ground X) (l : List I) (K low q : ℝ) (H O : ℕ) :=
  ∑ y, (ensemble I q low).prob (D.leak G l K low H O y)

theorem brief_total (C : Chart 3 N G) {b : ℝ}
    (w : D.lost G l K low q H O ≤ vol X * b) (r k T : ℕ) (γ ε : ℝ) :
    D.totalBrief G l K low q r k T H O γ ε ≤
      vol X * briefPrice (vol X) K (rate (2^k)) γ ε T r H O (rateVolume (T+H) * b) := by
  unfold totalBrief
  apply (increasing_brief ..).total
  rw [mul_left_comm]
  exact (mass_in_balls C (T+H) _ (fun x => ((ensemble I q low).prob_mem
    (D.leak G l K low H O x)).1)).trans
    (mul_le_mul_of_nonneg_left w (by unfold rateVolume; positivity))



theorem brief_mean {Ω : Type} [Fintype Ω] (C : Chart 3 N G) (μ : Law Ω)
    (Y : Ω → Probe I X) {b : ℝ} (w : μ.E (fun o => (Y o).lost G l K low q H O) ≤ vol X * b)
    (r k T : ℕ) (γ ε : ℝ) :
    μ.E (fun o => (Y o).totalBrief G l K low q r k T H O γ ε) ≤
      vol X * briefPrice (vol X) K (rate (2^k)) γ ε T r H O (rateVolume (T+H) * b) := by
  simp only [totalBrief,Law.sum]
  obtain ⟨a,c,hc,t⟩ := increasing_brief (vol X) K (rate (2^k)) γ ε T r H O
  simp only [t,Law.add,Law.const_mul,Law.const,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    card_univ]
  rw [← Law.sum]
  have z (o : Ω) :
      (∑ x, (Y o).leakMass G l K low q H O x T) ≤
        rateVolume (T+H) * (Y o).lost G l K low q H O :=
    mass_in_balls C _ _ fun x => ((ensemble I q low).prob_mem
      ((Y o).leak G l K low H O x)).1
  have u := μ.mono z
  rw [Law.const_mul] at u
  have p := mul_le_mul_of_nonneg_left (u.trans
    (mul_le_mul_of_nonneg_left w (by unfold rateVolume; positivity))) hc
  unfold vol at *
  linarith only [p]


end Probe
end Gap

end PD3
