module

public import PD3.GapScales
public import PD3.Tune
public import PD3.WindTuning

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
variable {a f g : ℕ → ℝ}

/-- Eventual control by a fixed natural power, with constants absorbed. -/
def Below (a f : ℕ → ℝ) := ∃ k : ℕ, ∀ᶠ n in atTop, 2 ≤ a n ∧ |f n| ≤ a n ^ k

namespace Below

theorem const (ha : Tendsto a atTop atTop) (x : ℝ) : Below a (fun _ => x) := by
  refine ⟨1,?_⟩
  filter_upwards [ha.eventually (eventually_ge_atTop 2),ha.eventually (eventually_ge_atTop |x|)]
    with n b h
  exact ⟨b,by rwa [pow_one]⟩

theorem base (ha : Tendsto a atTop atTop) : Below a a := by
  refine ⟨1,?_⟩
  filter_upwards [ha.eventually (eventually_ge_atTop 2)] with n b
  exact ⟨b,by rw [abs_of_nonneg (by linarith : 0 ≤ a n),pow_one]⟩

theorem mono (h : Below a g) (v : ∀ᶠ n in atTop, |f n| ≤ g n) : Below a f := by
  obtain ⟨k,b⟩ := h
  exact ⟨k,(v.and b).mono fun n ⟨u,l,m⟩ => ⟨l,u.trans ((le_abs_self _).trans m)⟩⟩

theorem abs (h : Below a f) : Below a (fun n => |f n|) := by
  simpa [Below] using h

theorem add (h : Below a f) (v : Below a g) : Below a (fun n => f n + g n) := by
  obtain ⟨k,b⟩ := h
  obtain ⟨l,c⟩ := v
  refine ⟨k+l+1,?_⟩
  filter_upwards [b,c] with n hn ln
  have u : 1 ≤ a n := by linarith only [hn.1]
  refine ⟨hn.1,(abs_add_le ..).trans ?_⟩
  rw [pow_succ']
  have q : 0 ≤ a n ^ (k+l) := pow_nonneg (zero_le_one.trans u) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn.1 q)
  rw [two_mul]
  exact add_le_add (hn.2.trans (pow_le_pow_right₀ u (by omega)))
    (ln.2.trans (pow_le_pow_right₀ u (by omega)))

theorem mul (h : Below a f) (v : Below a g) : Below a (fun n => f n * g n) := by
  obtain ⟨k,b⟩ := h
  obtain ⟨l,c⟩ := v
  refine ⟨k+l,?_⟩
  filter_upwards [b,c] with n hn ln
  rw [abs_mul,pow_add]
  exact ⟨hn.1,mul_le_mul hn.2 ln.2 (abs_nonneg _) ((abs_nonneg _).trans hn.2)⟩

theorem pow (h : Below a f) (r : ℕ) : Below a (fun n => f n ^ r) := by
  obtain ⟨k,b⟩ := h
  refine ⟨k*r,?_⟩
  filter_upwards [b] with n hn
  rw [abs_pow,pow_mul]
  exact ⟨hn.1,pow_le_pow_left₀ (abs_nonneg _) hn.2 _⟩

theorem div (h : Below a f) (v : Below a (fun n => (g n)⁻¹)) :
    Below a (fun n => f n / g n) := by
  simpa only [div_eq_mul_inv] using h.mul v

end Below

end Gap.Wind

end PD3
