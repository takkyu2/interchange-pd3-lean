module

public import PD3.TagWindow

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Pool

variable {n t m R L : ℕ} {s p ρ σ ε : ℝ}

theorem tag_segment {Ω A : Type} [Fintype Ω] (P : Law Ω) {F : Ω → A} {τ : Ω → ℝ}
    {u : ℕ → Ω → Ω} (hu : ∀ i, Preserves P (u i)) (ht : ∀ i x, τ (u i x) = τ x)
    (h₁ : ∀ x, |τ x| ≤ 1) (h₀ : P.E τ = 0) (he : 0 < ε) (hl : 0 < L)
    (k : Mix P F u R L 1 (ε^2/2)) (r : (2*(R:ℝ)+1)*1^2 ≤ L*(ε^2/2)^2) :
    norm₁ P (avg P F τ) ≤ ε := by
  let g := avg P F τ
  have a := segment P le_rfl k (fun j _ => hu j) (avg_local P F τ)
    (fun _ h => avg_bound P F (fun x _ => h₁ x) h)
    (by rw [avg_total,h₀,abs_zero];positivity) (by positivity) r
  let w x := ∑ i ∈ range L, g (u i x)
  have b : P.E (fun x => w x*τ x) = L * P.E (fun x => g x ^ 2) := by
    simp only [w,sum_mul,Law.sum]
    have f (j) : P.E (fun x => g (u j x)*τ x) = P.E (fun x => g x^2) := by
      have y := hu j (fun x => g x*τ x)
      simp only [ht] at y
      simp_rw [_root_.sq]
      exact y.trans (pull P (avg_local P F τ) τ).symm
    simp only [f,sum_const,card_range,nsmul_eq_mul]
  have c : P.E (fun x => w x*τ x) ≤ norm₁ P w := P.mono fun x =>
    (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_of_le_one_right (abs_nonneg _) (h₁ x)))
  rw [b] at c
  apply le_of_sq_le_sq _ he.le
  apply (exp_rms P g).trans
  exact le_of_mul_le_mul_left ((c.trans a).trans_eq (by ring)) (by positivity : (0:ℝ) < L)

set_option synthInstance.maxSize 512

theorem tag_average (p : ℝ) (h : 0 < ε) (N : ℕ) :
    ∃ J, ∀ n ≥ J, ∀ t ≥ J, ∀ (R : ℕ), R ≤ N → ∀ (s ρ σ : ℝ) (m : ℕ)
      (τ : Both n t s m → ℝ), Invariant walk τ → (∀ x, |τ x| ≤ 1) →
      (pooled n t s ρ σ p m).E τ = 0 →
        norm₁ (pooled n t s ρ σ p m) (avg (pooled n t s ρ σ p m) (view walk rawAt R) τ) ≤ ε := by
  obtain ⟨L,y⟩ := exists_nat_gt ((2*((2*N:ℕ):ℝ)+1)*1^2/(ε^2/2)^2)
  have z := (div_lt_iff₀ (by positivity)).mp y
  have l : 0 < L := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) y)
  refine ⟨2*(N+L),fun n b t c R r s ρ σ m τ w h₁ u => ?_⟩
  refine tag_segment _ (u := path walk 0 0) (fun _ => walk_preserves.1 _) (fun _ _ => w _ _)
    h₁ u h l (window_mix (R := R) ρ σ p (by unfold side;omega) (by unfold side;omega) 0 1 _) ?_
  exact le_trans (by gcongr) z.le

end Gap.Pool

end PD3
