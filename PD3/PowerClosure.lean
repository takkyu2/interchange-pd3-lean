module

public import PD3.PowerLadder

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment

def scale (e n : ℕ) := 8 * master e * (deletionDepth n + 1)
def tolerance (e n : ℕ) := 8 * (master e + joinPrice e (scale e n) + 1)

theorem scale_pos (e n : ℕ) : 0 < scale e n := by
  have := zero_lt_one.trans_le (master_one e)
  have := depth_pos n
  unfold scale
  positivity

theorem tolerance_one (e n : ℕ) : 1 ≤ tolerance e n := by
  have := joinPrice_pos e (scale_pos e n).le
  unfold tolerance
  linarith [master_one e]

theorem close_scalar {X F Q H A J D L C R : ℝ} (x : 0 ≤ X) (q : 0 ≤ Q)
    (j : 0 ≤ J) (d : 0 ≤ D) (w : 0 ≤ C)
    (l : L = 8*H*(D+1)) (t : R = 8*(H+J+1))
    (z : X ≤ H*(F+Q)) (a : R*Q ≤ C+2*X)
    (s : L*(F-A) ≤ D*(2*(X+J*Q))) :
    X ≤ 2*H*A + C := by
  have k : 4*H*(F-A) ≤ X+J*Q := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(D+1) by positivity)
    rw [l] at s
    linarith only [s,x,mul_nonneg j q]
  rw [t] at a
  linarith only [k,z,a,q,w,mul_nonneg j q]

end Current.Moment

end PD3
