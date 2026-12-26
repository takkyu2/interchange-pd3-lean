module

public import PD3.ScreenFlow

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {π τ : Equiv.Perm S} {P U A : Finset S} {x y : S}
  {c : Wiring S G} {p : G → Law Bool} {w v : G → Bool} {g : S → S → ℝ}

theorem screened_total {H F : (G → Bool) → ℝ}
    (p : G → Law Bool)
    (a : ∀ v w, reveal c P A v = reveal c P A w → H v = H w) :
    (joint p).E (fun v => H v * F v) =
      (joint p).E (fun w => H w * (joint p).cond (reveal c P A) w F) := by
  rw [← Law.total (joint p) (reveal c P A) (fun v => H v * F v)]
  refine (joint p).congr fun w => ?_
  rw [← Law.cond_mul]
  exact Law.cond_congr _ _ _ fun v e => congrArg (· * F v) (a v w e)

theorem screen_weight (p : G → Law Bool) (d : A ⊆ P) (q : Conserved c g)
    {H : (G → Bool) → ℝ} (u : ∀ w, 0 ≤ H w)
    (a : ∀ v w, reveal c P A v = reveal c P A w → H v = H w) :
    (joint p).E (fun v => H v * otherArcs (c.perm v) P A g) ≤
      (joint p).E (fun w => H w * screenEnergy c p P A g w) := by
  rw [screened_total p a]
  exact (joint p).mono_on fun w hw => mul_le_mul_of_nonneg_left (screen_bound d hw q) (u w)

theorem cond_upper {Ω I : Type*} [Fintype Ω] (μ : Law Ω) (F : Ω → I)
    (w : Ω) (e : 0 < μ.mass w) (f : Ω → ℝ) {M : ℝ}
    (b : ∀ v, 0 < μ.mass v → f v ≤ M) : μ.cond F w f ≤ M := by
  refine le_trans ?_ (μ.cond_const F e M).le
  rw [Law.cond,Law.cond]
  exact div_le_div_of_nonneg_right
    (μ.mono_on fun v h => mul_le_mul_of_nonneg_left (b v h) (ind_mem _).1) (μ.prob_mem _).1

end Current

end PD3
