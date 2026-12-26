module

public import PD3.TestControl

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind Pulse
variable {s η L b Q : ℝ} {n r m k j M : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {y : I → Point 3 n} {C : Finset Loc}
  {f : ℝ → ℝ} {w : ℕ → ℕ → ℝ}

def GridNegative (w : ℕ → ℕ → ℝ) :=
  (∀ j, w 1 j = 0) ∧ ∀ k : ℕ, 2 ≤ k → mixZ k (w k) ≤ 0 ∧ mixT k (w k) ≤ 0

theorem mix_nonpos (t : GridNegative w) (S : Finset I) (y : I → ℝ) :
    (shuffle S).E (fun σ => moment S (byCard w S) σ y) ≤ 0 := by
  rcases lt_or_ge S.card 2 with h|h
  · rcases (show S.card = 0 ∨ S.card = 1 by omega) with a|a
    · rw [card_eq_zero.mp a]; simp [moment]
    simp [moment,byCard,a,t.1]
  rw [byCard,weight_mean S _ _ h]
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (t.2 _ h).1
    (sum_nonneg fun _ _ => sq_nonneg _)) (mul_nonpos_of_nonpos_of_nonneg
      (t.2 _ h).2 (sq_nonneg _))

variable (I) in
theorem mixAt_nonpos (s : ℝ) (n r : ℕ) (t : GridNegative w) :
    (∫ ω, mixAt s n r (byCard (I := I) w) ω ∂law 3 s) ≤ 0 := by
  apply integral_nonpos
  intro ω
  exact (Law.mono (batch I (Point 3 n)) fun x =>
    mix_nonpos t (liveSet s n ω r x) (entries s n ω x)).trans_eq (Law.const ..)

theorem rate_slow {Q L : ℕ → ℝ} (a : Polylog Q) (l : Polylog L) (η : ℝ) :
    Polylog (fun n => chargeRate (Q n) (L n) η) := by
  simp only [chargeRate,div_eq_mul_inv]
  exact ((slow_const 2).add a).add ((l.mul (slow_const _)).mul (slow_const _))

def Transfers (s η : ℝ) :=
  ∀ (f : ℕ → ℝ → ℝ) (w : ℕ → ℕ → ℕ → ℝ) (L b u : ℕ → ℝ),
    Polylog u → (∀ᶠ n in atTop, 0 ≤ u n) → Polylog L →
    Tendsto (fun n => (u n * (∫ ω, Phi s n ω ∂law 3 s)) * b n) atTop (𝓝 0) →
    (∀ᶠ n in atTop, 0 ≤ L n ∧ 0 ≤ b n ∧ GridUpper (f n) (w n) η (L n) (b n) ∧
      GridNegative (w n)) →
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, u n * (∫ ω, weighted s n (f n) ω ∂law 3 s) < ε

theorem transfer :
    ∀ᶠ s : ℝ in atTop, ∃ η : ℝ, 0 < η ∧ Transfers s η := by
  obtain ⟨s₀,_,t⟩ := three_dimensions
  filter_upwards [snap_mix,choose_short,debit_paid,mass_limit,eventually_ge_atTop s₀,
    eventually_gt_atTop 0] with s x c d v hs' hs
  obtain ⟨R,k,z,mix⟩ := x
  have hθ := (t s hs').2.2.1
  obtain ⟨η,p,y⟩ := exists_between hθ
  unfold MassLimit at v
  have cut : ∀ᶠ n in atTop, η ≤ Nm s n / V n := v.eventually (le_mem_nhds y)
  refine ⟨η,p,?_⟩
  intro f w L b u up un lp bp h ε ep
  obtain ⟨Q,M,r,good,l⟩ := c u up k R z
  obtain ⟨m,a,g,j⟩ := d k R z _ (up.mul (rate_slow r lp η))
  let w' (n : ℕ) := if ∀ k j, |w n k j| ≤ 1 then w n else fun _ _ => (0:ℝ)
  have unit (n : ℕ) (S : Finset (Fin (m n))) (i : ℕ) :
      |byCard (w' n) S i| ≤ 1 := by
    unfold byCard w'
    split
    · exact ‹∀ k j, |w n k j| ≤ 1› _ _
    simp
  have e := mix m g (fun n => byCard (w' n)) unit u up
  have all := (((bp.add l).add j).sub e)
  simp only [add_zero,sub_zero] at all
  filter_upwards [cut,good,un,h,all.eventually (gt_mem_nhds ep)]
    with n v' G A H E
  have : Nonempty (Fin (m n)) := ⟨⟨0,a n⟩⟩
  have eq : w' n = w n := ite_eq_left H.2.2.1.2.1
  rw [eq] at E
  have o := mul_le_mul_of_nonneg_left (weighted_mean (Fin (m n)) hs p v' H.1
    G.1 G.2.1 G.2.2 H.2.1 H.2.2.1) A
  have F := mul_nonpos_of_nonneg_of_nonpos A
    (mixAt_nonpos (Fin (m n)) s n (R n) H.2.2.2)
  linarith only [E,o,F]

end Marks

end PD3
