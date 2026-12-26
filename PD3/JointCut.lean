module

public import PD3.ObservationLaw
public import PD3.WindingLimit
public import PD3.PoolSelect

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open scoped ENNReal NNReal BoundedContinuousFunction
namespace Together
open ArcRoot
variable {s K θ : ℝ} {k n m : ℕ}

abbrev Record (k : ℕ) := Observation k × ℝ

def evaluate (s : ℝ) (n k : ℕ) (Y : Ω → ℝ) (g : Record k → ℝ) (ω : Ω) :=
  (roots s n k ω).E fun r => g (sampleAt s n k ω r, Y ω)

def test (s : ℝ) (n k : ℕ) (g : Record k → ℝ) :=
  ∫ ω, evaluate s n k (Phi s n) g ω ∂law 3 s

def limit (θ K : ℝ) (k : ℕ) (z : Sticks × Noise) : Record k :=
  (limiting θ K k z, phiInf K z)

def Simultaneous (s K : ℝ) :=
  ∀ k : ℕ, ∀ g : Record k →ᵇ ℝ, Tendsto (fun n => test s n k g) atTop
    (𝓝 (∫ z, g (limit (theta 3 s) K k z) ∂target))

theorem project_roots (s : ℝ) (n : ℕ) (ω : Ω) (h : k ≤ m) (f : Observation k → ℝ) :
    ((roots s n m ω).E fun r => f (sampleAt s n m ω r ∘ Fin.castLE h)) =
      conditional s n k f ω := by
  exact Gap.Pool.select_bits (fun i : Fin m => pick n (cycleAt s n ω i.val))
    (Fin.castLE_injective h) (fun a => f (sampleAt s n k ω a))

def jointCut (k m : ℕ) : C(Observation (k+m), Record k) where
  toFun x := (x ∘ Fin.castLE (Nat.le_add_right k m),
    min (∑ i : Fin m, ((x (Fin.castLE (Nat.le_add_left m k) i)).2 1 0)^2) (m:ℝ))
  continuous_toFun := by
    unfold comp
    fun_prop

theorem jointCut_limit (θ K : ℝ) (k m : ℕ) (z : Sticks × Noise) :
    jointCut k m (limiting θ K (k+m) z) = (limiting θ K k z,cutInf K m z) := by
  apply Prod.ext
  · rfl
  rw [cutInf,clipSum,← Fin.sum_univ_eq_sum_range]
  rfl

theorem jointCut_sample {ω : Ω} {r : Fin (k+m) → Point 3 n}
    (a : 0 < (roots s n (k+m) ω).mass r) :
    jointCut k m (sampleAt s n (k+m) ω r) =
      (sampleAt s n (k+m) ω r ∘ Fin.castLE (Nat.le_add_right k m),cutEnergy s n m ω) := by
  apply Prod.ext
  · rfl
  rw [cutEnergy,clipSum,← Fin.sum_univ_eq_sum_range]
  simp only [jointCut,ContinuousMap.coe_mk,observed_end a]
  rfl

theorem jointCut_mean (s : ℝ) (n k m : ℕ) (g : Record k → ℝ) (ω : Ω) :
    conditional s n (k+m) (g ∘ jointCut k m) ω =
      evaluate s n k (cutEnergy s n m) g ω := by
  refine Eq.trans ?_ (project_roots s n ω (Nat.le_add_right k m)
    (fun x => g (x,cutEnergy s n m ω)))
  refine Law.congr_on _ fun r hr => ?_
  rw [comp_apply,jointCut_sample hr]

theorem truncated (a : Joint s K) (m : ℕ) (g : Record k →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, evaluate s n k (cutEnergy s n m) g ω ∂law 3 s) atTop
      (𝓝 (∫ z, g (limiting (theta 3 s) K k z, cutInf K m z) ∂target)) := by
  have b := a (k+m) (g.compContinuous (jointCut k m))
  change Tendsto (fun n => ∫ ω, conditional s n (k+m) (g ∘ jointCut k m) ω ∂law 3 s) atTop
    (𝓝 (∫ z, g (jointCut k m (limiting (theta 3 s) K (k+m) z)) ∂target)) at b
  simp only [jointCut_mean,jointCut_limit] at b
  exact b

end Together

end PD3
