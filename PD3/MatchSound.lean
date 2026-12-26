module

public import PD3.MatchGate

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool CurrentBand Wind
variable {q e M U : ℕ} {ε : ℝ}

variable {R B K : ℕ} {u : ℝ}

variable {A : Setup} {b : ℝ} {l : List (Indices 3 n s m)}

theorem pin_chance (p : ℝ) (h : ρ ∈ Set.Ioc 0 1) :
    (rooted (lot n s ρ p m)).prob (fun x => ¬ x.2 ∉ x.1.1) = ρ := by
  simp only [not_not,rooted,Law.prob,Law.pair_E,uniform_E,sum_ind,vol_eq]
  unfold lot experiment
  rw [Law.pair_E]
  simp only [Law.const,vol_eq,mul_div_cancel_right₀ _ (V_pos n).ne']
  simp only [div_eq_mul_inv,Law.mul_const,Marks.bern_count _ h.1.le h.2,vol_eq]
  rw [mul_comm,← mul_assoc,inv_mul_cancel₀ (V_pos n).ne',one_mul]

theorem sound_bound (y : Funded A b ρ l) (h : ρ ∈ Set.Ioc 0 1) (D : Depth)
    (v : (rooted (lot n s ρ A.p m)).prob (fun x => ¬Clear D R x) ≤ u) :
    (rooted (lot n s ρ A.p m)).prob (fun x => ¬Sound A l D R x) ≤
      missed A.B A.r n + (u + count R * ρ) := by
  have a : (rooted (lot n s ρ A.p m)).prob (fun x => ¬Pool.usable A l x.1) ≤
      missed A.B A.r n := rooted_mean _ _ (fun _ => y.2.2.2.1)
  exact and_bound _ a (and_bound _ v
    (neighbors_bound _ R (fun x => x.2 ∉ x.1.1) (pin_chance A.p h).le))

theorem missed_small (A : Setup) (h : 0 < ε) :
    ∀ᶠ n in atTop, missed A.B A.r n ≤ ε := by
  filter_upwards [missed_rapid A.B A.r 1,sideR_top.eventually (eventually_ge_atTop (1/ε))]
    with n g b
  rw [pow_one] at g
  rw [div_le_iff₀ h,mul_comm] at b
  exact (le_abs_self _).trans (le_of_mul_le_mul_right (g.trans b) (sideR_pos n))

theorem raise_finance {Q : ℕ} (y : Finance s A b q) (g : q ≤ Q) :
    Finance s A b Q := by
  obtain ⟨h,r,u,x,j,v,f⟩ := y
  refine ⟨h,r,u,x,j,?_,?_⟩
  · intro e d
    filter_upwards [v e d,logSide_top.eventually (eventually_ge_atTop 1)] with n z w
    exact fun ρ t => z ρ (weaker t w g)
  intro ε a
  filter_upwards [f ε a] with k y
  intro e d
  filter_upwards [y e d,logSide_top.eventually (eventually_ge_atTop 1)] with n z w
  exact fun ρ t => z ρ (weaker t w g)

def Matched (s : ℝ) (A : Setup) (b : ℝ) (q : ℕ) :=
  Finance s A b q ∧
  ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ D : Depth, ∀ e : ℕ, ∀ᶠ n in atTop,
  ∀ ρ, Region e q n ρ → ∀ᶠ m in atTop, ∀ l : List (Indices 3 n s m), Funded A b ρ l →
    (rooted (lot n s ρ A.p m)).prob (fun x => ¬Sound A l D R x) ≤ ε

theorem matched :
    ∀ᶠ s : ℝ in atTop, ∃ (A : Setup) (b : ℝ) (q : ℕ), Matched s A b q := by
  filter_upwards [finance,clear_boxes] with s f c
  obtain ⟨A,b,r,y⟩ := f
  obtain ⟨k,t⟩ := c
  have p := y.2.2.1
  have z := y.2.2.2.1
  refine ⟨A,b,r+k,raise_finance y (by omega),?_⟩
  intro ε h R
  have q : 0 < ε/3 := by positivity
  obtain ⟨D,g⟩ := t (r+k) (by omega) A.p p (by linarith) _ q R
  refine ⟨D,fun e => ?_⟩
  have j := count_pos R
  filter_upwards [g e,missed_small A q,density_small e (div_pos q j)] with n f₁ f₂ f₃
  intro ρ u
  filter_upwards [f₁ ρ u] with m v
  intro l w
  apply (sound_bound w u.1 D v).trans
  linarith only [f₂,(le_div_iff₀ j).mp (f₃ _ u.2.2)]

end Gap.Sync

end PD3
