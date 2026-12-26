module

public import PD3.CoarseDivide

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

variable {D J : Finset I} {M t z m K θ : ℝ} {f : I → ℝ}

open Gap Gap.Wind Pin Pulse TraceArc MarkedCurrent PD3.Dyadic VectorOrder
variable {s ρ : ℝ} {n r k Q q₀ : ℕ} {R : ℕ → ℕ} {ω : Ω}
  {P : Finset (Point 3 n)} {x : I → Point 3 n} {c : Bool}

def signal (s : ℝ) (n : ℕ) (c : Bool) (ω : Ω) (x : Point 3 n) :=
  along c (fun d => stepAt s n ω d x)

def unpaid (s : ℝ) (n : ℕ) (c : Bool) (P : Finset (Point 3 n)) (ω : Ω) :=
  (∑ x ∈ dead (physical s n ω) P, signal s n c ω x)^2

def observed (s : ℝ) (n : ℕ) (c : Bool) (P : Finset (Point 3 n)) (ω : Ω) :=
  arcSquares (physical s n ω) P (signal s n c ω)

def statistic (s : ℝ) (n : ℕ) (c : Bool) (m θ t K : ℝ)
    (P : Finset (Point 3 n)) (ω : Ω) :=
  score K t (θ*m*unpaid s n c P ω) (observed s n c P ω)

theorem step_zero (s : ℝ) (n : ℕ) (ω : Ω) (d : Fin 3) :
    ∑ x, stepAt s n ω d x = 0 := by
  have h : ∑ x ∈ sites 3 n, lift s n ω x = 0 :=
    word_center _ _ (history_support s n ω)
  rw [← sum_attach] at h
  have u : ∑ x : Point 3 n, lift s n ω x.val d = 0 := by
    have v := congrFun h d
    rw [Finset.sum_apply] at v
    exact v
  rw [show (∑ x, stepAt s n ω d x) =
    (∑ x : Point 3 n, (lift s n ω x.val d:ℝ))/Real.sqrt (V n) from (sum_div ..).symm]
  rw [← Int.cast_sum,u,Int.cast_zero,zero_div]

theorem signal_zero (s : ℝ) (n : ℕ) (c : Bool) (ω : Ω) :
    ∑ x, signal s n c ω x = 0 := by
  cases c
  · exact step_zero s n ω 0
  change ∑ x, (stepAt s n ω 0 x + stepAt s n ω 1 x) = 0
  rw [sum_add_distrib,step_zero,step_zero,add_zero]

omit [DecidableEq I] in
theorem along_received (s : ℝ) (n : ℕ) (c : Bool) (ω : Ω) (w : I → Point 3 n) :
    along c ∘ xVector s n ω w = received (physical s n ω) w (signal s n c ω) := by
  funext i
  cases c
  · rfl
  simp only [comp_apply,along,ite_true,xVector,receipt,outgoing,reward,paid,received,tailFlow,
    signal,sum_add_distrib]
  rfl

theorem reading_clean (h : Clean (physical s n ω) x r)
    (J : Finset I) (c : Bool) (m θ t K : ℝ) :
    let S := liveSet s n ω r x
    let y := xVector s n ω x
    let σ := order (physical s n ω) x
    reading J c m θ t K S σ (xLength s n ω x) y =
      keep S J m θ t (along c ∘ y) * statistic s n c m θ t K (J.image x) ω := by
  dsimp only [reading,witness]
  rw [along_received,actual_net h _ _ _ _ (signal_zero ..),actual_energy h]
  rfl

theorem observed_axis (s : ℝ) (n : ℕ) (P : Finset (Point 3 n)) (ω : Ω) :
    observed s n false P ω = costAt s n P ω := congrFun (axial_first s n P) ω

theorem observed_diag (s : ℝ) (n : ℕ) (P : Finset (Point 3 n)) (ω : Ω) :
    observed s n true P ω = Pin.skew s n P 0 1 ω := rfl

def populationSet {X : Type} [Fintype X] (τ : Perm X) (r : ℕ) :=
  univ.filter fun x => Long τ x r

def missFit (s : ℝ) (n r : ℕ) (m θ t : ℝ) (P : Finset (Point 3 n)) (ω : Ω) :=
  ind (¬ Fits (P ∩ populationSet (physical s n ω) r) m θ t)

omit [DecidableEq I] in
theorem live_long (d : ¬defect (physical s n ω) x r) (i : I) :
    i ∈ liveSet s n ω r x ↔ Long (physical s n ω) (x i) r := by
  rw [liveSet,roster_iff d,long_physical,long_iff (box_inj ..) (box_mem s n ω) (x i).property]
  rfl

theorem missFit_eq (d : ¬defect (physical s n ω) x r)
    (J : Finset I) (m θ t : ℝ) :
    missFit s n r m θ t (J.image x) ω =
      ind (¬ Fits (J ∩ liveSet s n ω r x) m θ t) := by
  have g : J.image x ∩ populationSet (physical s n ω) r =
      (J ∩ liveSet s n ω r x).image x := by
    ext y
    simp only [mem_inter,mem_image,populationSet,mem_filter,mem_univ,true_and,live_long d]
    constructor
    · rintro ⟨⟨i,u,rfl⟩,v⟩
      exact ⟨i,⟨u,v⟩,rfl⟩
    rintro ⟨i,⟨u,v⟩,rfl⟩
    exact ⟨⟨i,u,rfl⟩,v⟩
  rw [missFit,g,Fits,Fits,width,width,card_image_of_injOn (stable_roster d).1.1.injOn]

theorem missFit_int (s : ℝ) (n r : ℕ) (m θ t : ℝ) (P : Finset (Point 3 n)) :
    Integrable (missFit s n r m θ t P) (law 3 s) :=
  state_integrable s n fun τ => ind (¬Fits (P ∩ populationSet τ r) m θ t)

end Coarse
end Marks

end PD3
