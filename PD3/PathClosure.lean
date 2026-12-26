module

public import PD3.PathUniform
public import PD3.PhysicalDiagonal

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Marks VectorOrder Blocks Detect ArcRoot
variable {s K : ℝ}

def WidePin (s K : ℝ) :=
  Tendsto (fun m : ℕ => Pin.mean s (1/m) (m^8) 0) atTop (𝓝 K)

theorem path_closure :
    ∀ᶠ s : ℝ in atTop, ∃ R m, admissible m R ∧
      ∀ K : ℝ, 0 ≤ K →
        (Joint s K ↔ RankedEnds s K) ∧ (Joint s K ↔ FDD s K) ∧
        (Joint s K ↔ Top s K) ∧ (Joint s K ↔ Score s K) ∧
        (Joint s K ↔ GramLimit s K R) ∧
        ((Joint s K ∧ WindingLimit s K) ↔ BernConcentration s K ∧ CrossLimit s K R) ∧
        ((Joint s K ∧ WindingLimit s K) ↔ BernConcentration s K ∧
          Match s K (unitVec 0 + unitVec 1)) := by
  filter_upwards [uniform_equivalence,grid_equivalence,endpoint_detection,scalar_criterion]
    with s u v h z
  obtain ⟨R,m,p,_,_,_,_,_,t⟩ := h
  refine ⟨R,m,p,fun K hk => ?_⟩
  obtain ⟨a,b,c,d,e⟩ := t K hk
  have j := u K hk
  have i := j.trans a
  have g : (Joint s K ∧ WindingLimit s K) ↔ RankedEnds s K ∧ WindingLimit s K :=
    and_congr j Iff.rfl
  exact ⟨j,j.trans (v K hk),i,i.trans b,(i.trans b).trans c,g.trans d,
    (g.trans e).trans (and_congr ((z K hk).1) Iff.rfl)⟩

theorem complete_iff :
    ∀ᶠ s : ℝ in atTop, ∃ R m, admissible m R ∧
      ∀ K : ℝ,
        (Conclusions s K ↔ 0 < K ∧ WidePin s K ∧ BernConcentration s K ∧ CrossLimit s K R) ∧
        (Conclusions s K ↔ 0 < K ∧ WidePin s K ∧ BernConcentration s K ∧
          Match s K (unitVec 0 + unitVec 1)) := by
  filter_upwards [path_closure,Pin.diagonal_iff,eventually_gt_atTop 0] with s h t hs
  obtain ⟨R,m,p,b⟩ := h
  refine ⟨R,m,p,fun K => ?_⟩
  have e : Conclusions s K ↔ 0 < K ∧ WidePin s K ∧ Joint s K ∧ WindingLimit s K := by
    have y := t (fun m => m^8) (Eventually.of_forall fun _ => le_rfl) K
    constructor
    · intro j
      obtain ⟨v,d⟩ := y.mp j.2.1
      exact ⟨v,d,j.2.2.2.1,j.2.2.2.2.1⟩
    rintro ⟨v,d,u,w⟩
    exact (conclusions_iff hs).mpr ⟨y.mpr ⟨v,d⟩,u,w.upper hs⟩
  constructor
  · exact e.trans (and_congr_right fun y => and_congr_right fun _ => (b K y.le).2.2.2.2.2.1)
  exact e.trans (and_congr_right fun y => and_congr_right fun _ => (b K y.le).2.2.2.2.2.2)

theorem complete_reduction :
    StrongTheorem ↔ ∀ᶠ s : ℝ in atTop, ∃ K : ℝ,
      0 < K ∧ WidePin s K ∧ BernConcentration s K ∧ Match s K (unitVec 0 + unitVec 1) := by
  constructor
  · rintro ⟨s₀,_,u⟩
    filter_upwards [eventually_ge_atTop s₀,complete_iff] with s v h
    obtain ⟨_,_,_,g⟩ := h
    obtain ⟨K,t⟩ := u s v
    exact ⟨K,(g K).2.mp t⟩
  intro h
  have p : ∀ᶠ s : ℝ in atTop, 0 < s ∧ ∃ K, Conclusions s K := by
    filter_upwards [h,complete_iff,eventually_gt_atTop 0] with s t g hs
    obtain ⟨_,_,_,e⟩ := g
    obtain ⟨K,y⟩ := t
    exact ⟨hs,K,(e K).2.mpr y⟩
  obtain ⟨s₀,e⟩ := eventually_atTop.1 p
  exact ⟨s₀,(e s₀ le_rfl).1,fun s v => (e s v).2⟩

end PD3
