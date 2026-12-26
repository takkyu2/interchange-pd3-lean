module

public import PD3.SpectrumCharge

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {V S Y Z A H : ℝ}

def invoice (M K : ℝ) (d τ e : ℕ) (V S A H : ℝ) :=
  (τ+2:ℝ)*(A*charge M K d τ e V S + M^2*H)

theorem invoice_pos (v : 0 ≤ V) (u : 0 ≤ S) (a : 0 ≤ A) (k : 0 ≤ H)
    (M K : ℝ) (d τ e : ℕ) :
    0 ≤ invoice M K d τ e V S A H := by
  unfold invoice charge base
  positivity

theorem Bound.weighted (a : Bound K M d τ e V S Y Z)
    (m : Fits M N d) (v : 0 ≤ V) (y : 0 ≤ Y) (z : 0 ≤ Z) (g : 0 ≤ A) (k : 0 ≤ H)
    (F : (X → ℝ) → ℝ) (G : Ground X)
    (w : F (fun _ => 1) ≤ A*(V+Y+Z/d) + H)
    (b : ∀ i ≤ τ, d ≤ 2^i → (∑ x, F (Tent.weight G (2^i) x)) ≤ A*(V+Y/d+Z/N) + H) :
    M*sumCost G M d τ F ≤ invoice M K d τ e V S A H := by
  have h := a.both m v y z
  have i := sumCost_le G m.positive.le d τ F w (by positivity) b
  refine (mul_le_mul_of_nonneg_left i m.positive.le).trans ?_
  have u := mul_le_mul_of_nonneg_left h.1 g
  have r := mul_le_mul_of_nonneg_right m.mono k
  have t := mul_le_mul_of_nonneg_left h.2 g
  have p := mul_le_mul_of_nonneg_left t (show 0 ≤ (τ:ℝ)+1 by positivity)
  unfold invoice
  linarith only [u,r,p]

end Spectrum
end Gap

end PD3
