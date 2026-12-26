module

public import PD3.ResolveTest
public import PD3.Passage

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks Gap Gap.Wind Pulse VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ζ : Fin k → R3}
  {s u η : ℝ} {n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}
open Separation
variable {A : ℝ}
open Real
variable {β : ℝ} {α : Fin k → ℝ}

def view (s : ℝ) (n r : ℕ) (t : Test I) (ω : Ω) (y : I → Point 3 n) :=
  t (liveSet s n ω r y) (Marks.order (physical s n ω) y)
    (xLength s n ω y) (xVector s n ω y)

theorem resolve_view [Nonempty I] {f : Ω → ℝ} {t : Test I}
    (a : 0 < η) (b : (r:ℝ)/V n ≤ η) (c : 0 ≤ A)
    (fi : Integrable f (law 3 s)) (fm : ∀ ω, |f ω| ≤ 1)
    (tm : VectorOrder.Small t 1)
    (e : ∀ ω y, resolved s n r k η ω y →
      |f ω - view s n r t ω y| ≤ A * samplingError s n r ω y) :
    |(∫ ω, f ω ∂law 3 s) - avg s n r t| ≤ 2 * (∫ ω, crowd s k η n ω ∂law 3 s) +
      (A + 2/min 1 η) * (∫ ω, Marks.budget I s n r ω ∂law 3 s) + 0 := by
  have h := xRead_int tm s n r
  have j : drawMean I n (fun ω y => f ω - view s n r t ω y) = (fun ω => f ω - xRead s n r t ω) := by
    funext ω
    rw [drawMean,Law.sub,Law.const]; rfl
  have w : drawMean I n (fun _ _ => 0) = (fun _ => 0) := funext fun _ => Law.const ..
  have u := resolve_integral (k := k) (s := s)
    (g := fun ω y => f ω - view s n r t ω y) (w := fun _ _ => 0)
    a b c (fun ω _ => (abs_sub ..).trans ((add_le_add (fm ω) (tm ..)).trans_eq (by norm_num)))
    (fun _ _ => le_rfl) (fun ω y z => by rw [add_zero]; exact e ω y z)
    (by rw [j]; exact fi.sub h) (by rw [w]; exact integrable_const _)
  rw [j,w,integral_zero,integral_sub fi h] at u
  exact u

def watched (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) : Test I :=
  fun S ρ _ b => trial S (phase α β) (project ζ b) ρ

def predicted (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) : Test I :=
  fun S ρ _ b => forecast S (phase α β) (matrix S (project ζ b)) ρ

theorem watched_small (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) :
    VectorOrder.Small (watched (I := I) ζ α β) 1 :=
  fun _ _ _ _ => abs_cos_le_one _

theorem predicted_small (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) :
    VectorOrder.Small (predicted (I := I) ζ α β) 1 :=
  fun _ _ _ _ => forecast_le ..

theorem avg_sub (s : ℝ) (n r : ℕ) (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) :
    avg s n r (discrepancy (I := I) ζ (phase α β)) =
      avg s n r (watched (I := I) ζ α β) - avg s n r (predicted (I := I) ζ α β) := by
  unfold avg
  rw [← integral_sub (xRead_int (watched_small (I := I) ζ α β) s n r) (xRead_int (predicted_small (I := I) ζ α β) s n r)]
  simp only [xRead,discrepancy,Law.sub,watched,predicted]


theorem watched_price [Nonempty I] (a : 0 < η) (b : (r:ℝ)/V n ≤ η)
    (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) :
    |(∫ ω, observed s n ζ α β ω ∂law 3 s) - avg s n r (watched (I := I) ζ α β)| ≤
    2 * (∫ ω, crowd s k η n ω ∂law 3 s) +
    (slope α + 2/min 1 η) * (∫ ω, Marks.budget I s n r ω ∂law 3 s) + 0 :=
  by
    refine resolve_view a b (slope_nn α) (observed_int s n ζ α β)
      ?_ (watched_small ζ α β) (k := k) ?_
    · intro ω
      rw [observed]
      exact abs_cos_le_one _
    intro ω y d
    rw [view,watched]
    exact d.true_trial ζ α β

theorem watched_limit {q : ℕ} (a : Ranked s) (b : 0 < theta 3 s) (p : admissible m R)
    (bu : Tendsto (budgetAvg s R (logRank q)) atTop (𝓝 0))
    (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) :
    Tendsto (fun n => (∫ ω, observed s n ζ α β ω ∂law 3 s) -
      avg s n (R n) (watched (I := Fin (logRank q n)) ζ α β)) atTop (𝓝 0) := by
  apply resolve_zero (U := fun _ => slope α) (W := fun _ => 0) a b p bu
    (by simpa only [mul_zero] using bu.const_mul (slope α)) tendsto_const_nhds k
  intro η hη
  filter_upwards [logRank_pos q] with n hn h
  let _ : Nonempty (Fin (logRank q n)) := ⟨⟨0,hn⟩⟩
  exact watched_price (I := Fin (logRank q n)) (s := s) hη h ζ α β

def PredictedLaw (s : ℝ) (R : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ), ∀ᶠ q : ℕ in atTop,
    Tendsto (fun n => (∫ ω, observed s n ζ α β ω ∂law 3 s) -
      avg s n (R n) (predicted (I := Fin (logRank q n)) ζ α β)) atTop (𝓝 0)

theorem predicted_of (a : Ranked s) (b : 0 < theta 3 s) (p : admissible m R)
    (bu : BatchSmall (fun q => budgetAvg s R (logRank q))) (g : EmpiricalLaw s R) :
    PredictedLaw s R := by
  intro k ζ α β
  filter_upwards [bu.limit,(g k ζ (phase α β)).limit] with q h t
  have u := (watched_limit a b p h ζ α β).add t
  simpa only [zero_add,avg_sub,sub_add_sub_cancel] using u



theorem predicted_law :
    ∀ᶠ s : ℝ in atTop, ∃ R m, admissible m R ∧ VectorReorders s R ∧ SnapMix s R ∧
      EmpiricalLaw s R ∧ PredictedLaw s R ∧
      BatchSmall (fun q => budgetAvg s R (logRank q)) ∧
      (∀ K, Diagonal s K R ↔ BernConcentration s K) := by
  obtain ⟨s₀,_,init⟩ := ranked_and_mass
  filter_upwards [empirical_law,budget_wide,eventually_ge_atTop s₀] with s t c d
  obtain ⟨R,m,p,v,h,g,w⟩ := t
  obtain ⟨_,b,a,_⟩ := init s d
  exact ⟨R,m,p,v,h,g,predicted_of a b p (c m R p) g,c m R p,w⟩


end Blocks

end PD3
