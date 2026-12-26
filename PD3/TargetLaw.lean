module

public import PD3.Roots
public import PD3.Sticks
public import PD3.Noise

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

/-- Sticks and Gaussian coordinates are sampled independently. -/
def target : Measure (Sticks × Noise) := sticks.prod wiener

def offset (p : ℕ → ℝ) (i : ℕ) (d : Fin 3) : ℝ :=
  (d.val:ℝ) + ∑ j ∈ range i, p j

def incr (a l : ℝ) (w : Noise) := w (a+l) - w a

/-- Consecutive subintervals inside [d,d+1] for each direction d.
The single subtraction in each direction ties all endpoints together. -/
def bridge (K : ℝ) (p : ℕ → ℝ) (w : Noise) (i : ℕ) : Trajectory where
  toFun u d := Real.sqrt K * (incr (offset p i d) (p i * (u:ℝ)) w -
    p i * (u:ℝ) * incr d.val 1 w)
  continuous_toFun := by
    apply continuous_pi
    intro d
    unfold incr
    fun_prop

def limiting (θ K : ℝ) (k : ℕ) (z : Sticks × Noise) : Observation k :=
  fun i => (θ * pd z.1 i.val, bridge K (pd z.1) z.2 i.val)

def wSq (K : ℝ) (z : Sticks × Noise) (i : ℕ) : ℝ :=
  bridge K (pd z.1) z.2 i 1 0 ^ 2

def phiInf (K : ℝ) (z : Sticks × Noise) : ℝ := ∑' i, wSq K z i

def cov (K : ℝ) (p : ℕ → ℝ) (i j : ℕ) (u v : unitInterval) (d e : Fin 3) : ℝ :=
  if d = e then K * ((if i = j then p i * min (u:ℝ) (v:ℝ) else 0) -
    p i * p j * (u:ℝ) * (v:ℝ)) else 0

def coordinate (K : ℝ) (p : ℕ → ℝ) (i : ℕ) (u : unitInterval) (d : Fin 3)
    (w : Noise) : ℝ := bridge K p w i u d

def scalarProcess (K : ℝ) (p : ℕ → ℝ) (a : ℕ × unitInterval × Fin 3) :=
  coordinate K p a.1 a.2.1 a.2.2

theorem zero_time (K : ℝ) (p : ℕ → ℝ) (w : Noise) (i : ℕ) : bridge K p w i 0 = 0 := by
  ext d
  simp [bridge,incr]

theorem endpoint_prefix (K : ℝ) (p : ℕ → ℝ) (w : Noise) (n : ℕ) (d : Fin 3) :
    ∑ i ∈ range n, bridge K p w i 1 d =
      Real.sqrt K * (incr d.val (∑ i ∈ range n, p i) w -
        (∑ i ∈ range n, p i) * incr d.val 1 w) := by
  induction n with
  | zero => simp [incr]
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ]
    simp only [bridge,incr,ContinuousMap.coe_mk,show ((1:unitInterval):ℝ) = 1 from rfl,mul_one,offset,add_assoc]
    ring

theorem endpoint_sum (K : ℝ) {p : ℕ → ℝ} (h : HasSum p 1) (w : Noise) :
    Tendsto (fun n => ∑ i ∈ range n, bridge K p w i 1) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro d
  have ht := h.tendsto_sum_nat
  have h1 := ((w.continuous.tendsto _).comp (ht.const_add (d.val:ℝ))).sub
      (tendsto_const_nhds (x := w d.val))
  have e := (h1.sub (ht.mul_const (incr d.val 1 w))).const_mul (Real.sqrt K)
  simp only [Pi.zero_apply,Finset.sum_apply,endpoint_prefix]
  simpa [incr,Function.comp_def] using e

end PD3
