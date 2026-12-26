module

public import PD3.PinCalibration
public import PD3.PathClosure

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Marks VectorOrder Blocks Detect ArcRoot
namespace Pin
variable {s K : ℝ}

/-- Both squares use the same set of pins on the same clock history. -/
def twoLoss (s p : ℝ) (n : ℕ) (K : ℝ) :=
  (chooseSet (Point 3 n) p).E fun P =>
    ∫ ω, ((axial s n P 0 ω-K)^2+(skew s n P 0 1 ω-2*K)^2) ∂law 3 s

def TwoPins (s K : ℝ) :=
  ∀ᶠ q : ℕ in atTop, Tendsto (fun n => twoLoss s (pinRate q n) n K) atTop (𝓝 0)

theorem two_eq (hs : 0 < s) (p : ℝ) (n : ℕ) (K : ℝ) :
    twoLoss s p n K = bernLoss s p n K + skewLoss s p n 0 1 (2*K) := by
  unfold twoLoss skewLoss
  simp_rw [axial_first,fun P => integral_add (costLoss_int hs n P K).1
    (skew_loss hs P 0 1 K).1]
  rw [Law.add]
  rfl

theorem two_iff (hs : 0 < s) (K : ℝ) :
    TwoPins s K ↔ BernConcentration s K ∧ BernSkew s (2*K) := by
  have y (p : ℝ) (n : ℕ) : 0 ≤ bernLoss s p n K := by
    have v := (chooseSet (Point 3 n) p).mono (fun P => integral_nonneg
      (μ := law 3 s) (fun ω => sq_nonneg (costAt s n P ω-K)))
    rwa [Law.const] at v
  have z (p : ℝ) (n : ℕ) : 0 ≤ skewLoss s p n 0 1 (2*K) :=
    (sq_nonneg _).trans (skew_sandwich hs p n 0 1 K).2.1
  constructor
  · intro h
    constructor
    · filter_upwards [h] with q a
      exact squeeze_zero (fun n => y _ n) (fun n => by
        rw [two_eq hs]; exact le_add_of_nonneg_right (z ..)) a
    filter_upwards [h] with q a
    exact squeeze_zero (fun n => z _ n) (fun n => by
      rw [two_eq hs]; exact le_add_of_nonneg_left (y ..)) a
  rintro ⟨a,b⟩
  filter_upwards [a,b] with q t v
  simpa only [two_eq hs,zero_add] using t.add v

theorem two_paths :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, 0 ≤ K →
      ((Joint s K ∧ WindingLimit s K) ↔ TwoPins s K) := by
  obtain ⟨s₀,_,init⟩ := ranked_and_mass
  filter_upwards [uniform_equivalence,mixture_law,scalar_criterion,skew_iff,
    eventually_ge_atTop s₀,eventually_gt_atTop 0] with s t y l f a hs
  obtain ⟨_,p,h,_,m₀,_⟩ := init s a
  obtain ⟨R,m,u,_,_,g,_,w,B,z⟩ := y
  intro K hk
  rw [two_iff hs,t K hk,(l K hk).1]
  constructor
  · rintro ⟨j,i⟩
    have b := ((top_of j).score hk p).gram hs p h m₀ u B g hk
    exact ⟨i,(f m R u K i).mp (b _ _)⟩
  rintro ⟨i,b⟩
  have d : Calibrated s K R (unitVec 0) (unitVec 0) := directional hs ((z K).mpr i) _ _ _
  exact ⟨(gram_polar hs d ((f m R u K i).mpr b)).ends p m₀ h w hk,i⟩


theorem two_conditions :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ,
      Conclusions s K ↔ 0 < K ∧ WidePin s K ∧ TwoPins s K := by
  filter_upwards [two_paths,diagonal_iff,eventually_gt_atTop 0] with s h t hs
  intro K
  have j := t (fun m => m^8) (Eventually.of_forall fun _ => le_rfl) K
  constructor
  · intro z
    obtain ⟨a,b⟩ := j.mp z.2.1
    exact ⟨a,b,(h K a.le).mp ⟨z.2.2.2.1,z.2.2.2.2.1⟩⟩
  rintro ⟨a,b,c⟩
  obtain ⟨g,w⟩ := (h K a.le).mpr c
  exact (conclusions_iff hs).mpr ⟨j.mpr ⟨a,b⟩,g,w.upper hs⟩

theorem two_reduction :
    StrongTheorem ↔ ∀ᶠ s : ℝ in atTop, ∃ K : ℝ, 0 < K ∧ WidePin s K ∧ TwoPins s K := by
  constructor
  · rintro ⟨s₀,_,u⟩
    filter_upwards [eventually_ge_atTop s₀,two_conditions] with s v h
    obtain ⟨K,t⟩ := u s v
    exact ⟨K,(h K).mp t⟩
  intro h
  have p : ∀ᶠ s : ℝ in atTop, 0 < s ∧ ∃ K, Conclusions s K := by
    filter_upwards [h,two_conditions,eventually_gt_atTop 0] with s t g hs
    obtain ⟨K,y⟩ := t
    exact ⟨hs,K,(g K).mpr y⟩
  obtain ⟨s₀,e⟩ := eventually_atTop.1 p
  exact ⟨s₀,(e s₀ le_rfl).1,fun s v => (e s v).2⟩


end Pin

end PD3
