module

public import PD3.BandWord

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

open Rewind
variable (A : Finset (Point 3 n)) (x : Point 3 n)

def total (s : ℝ) (P : Finset (Point 3 n)) (T : ℕ) (ω : Ω) :=
  Tent.band (tor n) (field d s P ω) T

def average (s p : ℝ) (T : ℕ) :=
  (chooseSet (Point 3 n) p).E fun P => ∫ ω, total d s (A ∪ P) T ω ∂law 3 s

abbrev setting (s : ℝ) (m : ℕ) :=
  board A univ x (fun _ : Indices 3 n s m => false)

theorem total_int (hs : 0 < s) (j : 0 < T) :
    Integrable (total d s A T) (law 3 s) := by
  have e := (trial_word (n := n) hs (k := 2) (C := (vol (Point 3 n))^5)
    (by unfold vol; positivity) (fun w => Tent.band (tor n) (perWord d A w) T)
    (fun w => band_cap d A w j)).1
  simp only [perWord_history] at e
  exact e

theorem single_limit (hs : 0 < s) (j : 0 < T) :
    Tendsto (fun m => (joint (gates n s m)).E
      ((setting A x s m).bandMode (tor n) (direction d) T)) atTop
      (𝓝 (∫ ω, total d s (insert x A) T ω ∂law 3 s)) := by
  have e := (trial_word (n := n) hs (k := 2) (C := (vol (Point 3 n))^5)
    (by unfold vol; positivity) (fun w => Tent.band (tor n) (perWord d (insert x A) w) T)
    (fun w => band_cap d _ w j)).2
  simp only [perWord_history,trial,field_sample d A univ x] at e
  exact e

theorem average_limit (hs : 0 < s) (p : ℝ) (j : 0 < T) :
    Tendsto (fun m => (setting A x s m).pinBand p (tor n) (direction d) T) atTop
      (𝓝 (average d (insert x A) s p T)) := by
  let μ := chooseSet (Point 3 n) p
  simp only [average,insert_union]
  exact tendsto_finsetSum univ fun P _ => (single_limit d (A ∪ P) x hs j).const_mul (μ.mass P)

def residual (s p : ℝ) (n M U : ℕ) :=
  torusTail 3 s M n - torusTail 3 s U n + Real.exp (-p*U)

theorem gap_limit (s p : ℝ) (M U : ℕ) :
    Tendsto (fun m => (setting A x s m).gapMass p M U) atTop (𝓝 (residual s p n M U)) := by
  have v (t : ℕ) := mesh_fraction s n t id (C := 1) (fun r hr =>
    (abs_of_nonneg hr.1).trans_le hr.2)
  have g := ((v U).sub (v M)).add_const (Real.exp (-p*U))
  simp only [id_eq,mean_fraction,sub_sub_sub_cancel_left] at g
  exact g


open Probe

theorem demand_continuous (S : Scales) (V : ℝ) (N T : ℕ) :
    Continuous (S.demand V N T) := by
  have c (V K ρ γ ε : ℝ) (T r H O : ℕ) :
      Continuous (briefPrice V K ρ γ ε T r H O) := by
    obtain ⟨a,b,_,h⟩ := increasing_brief V K ρ γ ε T r H O
    rw [funext h]
    fun_prop
  unfold Scales.demand stageBill leakPrice
  fun_prop


theorem from_mesh (hs : 0 < s) (p : ℝ) (j : 0 < T) (S : Scales) (U : ℕ)
    (h : ∀ᶠ m in atTop,
      let D := setting A x s m
      D.pinBand p (tor n) (direction d) T ≤
        S.demand (V n) (side n) T (D.gapMass p S.M U) +
        2*S.Q*(Rewind.cost n s * stepSize s m)) :
    average d (insert x A) s p T ≤
      S.demand (V n) (side n) T (residual s p n S.M U) := by
  have t := (demand_continuous S (V n) (side n) T).continuousAt.tendsto.comp
    (gap_limit A x s p S.M U)
  have e := t.add (((limit_size s).const_mul (Rewind.cost n s)).const_mul (2*S.Q))
  rw [mul_zero,mul_zero,add_zero] at e
  exact le_of_tendsto_of_tendsto (average_limit d A x hs p j) e h


end CurrentBand
end Gap

end PD3
