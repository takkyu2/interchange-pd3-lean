module

public import PD3.BandPhysical
public import PD3.PhysicalRoam
public import PD3.PhysicalBias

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

open Probe Probe.Layout Canopy Wind
variable {D U M B J i k t : ℕ} {u low δ ρ : ℝ}

theorem must_roam {X : Type} [Fintype X] (σ : Equiv.Perm X) (x : X)
    {S : Finset X} (a : S.card ≤ M) (v : Long σ x M) (h : M ≤ U) :
    roam x S U σ := by
  by_contra e
  have b : (range (M+1)).image (fun i => σ^[i] x) ⊆ S := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact of_not_not fun g => e ⟨i,(Nat.le_of_lt_succ (mem_range.mp hi)).trans h,g⟩
  have c := (card_le_card b).trans a
  rw [card_image_of_injOn (initial_inj σ.injective v),card_range] at c
  omega

theorem population (s : ℝ) (n r : ℕ) : torusTail 3 s r n =
    (spatialLaw s n).E (fun σ => Pulse.population σ r) := by
  rw [spatial_E]
  simp only [Pulse.population_eq]
  exact (mass_expectation s n r).2.symm

theorem via_roam {L : ℝ} (h : M ≤ U)
    (S : Point 3 n → Finset (Point 3 n)) (k : ∀ x, (S x).card ≤ M)
    (p : ∀ x, (spatialLaw s n).prob (fun σ =>
      roam x (S x) U σ ∧ (orbitIn univ σ x).card ≤ U) ≤ L) :
    torusTail 3 s M n - torusTail 3 s U n ≤ L := by
  rw [population,population,← Law.sub]
  unfold Pulse.population
  simp only [← Law.sub]
  rw [Law.swap]
  refine (Law.mono _ (g := fun _ => L) ?_).trans_eq (Law.const ..)
  intro x
  refine (Law.mono _ ?_).trans (p x)
  intro σ
  by_cases a : Long σ x M
  · by_cases b : Long σ x U
    · rw [ind_true a,ind_true b,sub_self]
      exact (ind_mem _).1
    rw [ind_true a,ind_false b,ind_true ⟨must_roam σ x (k x) a h,short_card _ _ _ _ b⟩,sub_zero]
  rw [ind_false a]
  exact (sub_nonpos.mpr (ind_mem _).1).trans (ind_mem _).1


def limitCut (D : ℕ) := (2*(2*D)+1)^3

def returnLoss (V : ℝ) (B m i N D t : ℕ) (s δ low u : ℝ) :=
  4 * (8 * anchorLoss B (Wind.offset m i) (B^m) (width B (B^m) i) t (32*s/low) low / D +
    depthCost B (B^m) N i ((u^104)^2) + badFlags V s δ low)

theorem return_bound (g : RangeOK B (side n) J) (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/u^104) (cost : Costs B P.n u s δ) (hs : 8*P.s.u ≤ s)
    (tp : Moving.Top (side n) t) (level : Wind.offset P.n i ≤ J)
    (sz : 16 ≤ B^P.n) (hp : 0 < low) (hb : low ≤ 1/2)
    (m : width B (B^P.n) i ≤ D) (dn : 4*D < side n)
    (line : (U:ℝ)*((2*D+1:ℕ):ℝ) ≤ V n/16) (sparse : (U:ℝ)*capacity P.a i ≤ V n/2)
    (cut : limitCut D ≤ U) :
    torusTail 3 s (limitCut D) n - torusTail 3 s U n ≤
      returnLoss (V n) B P.n i (side n) D t s δ low u := by
  apply via_roam cut (fun x => ball (tor n) x (2*D)) (fun x => (world n).ball_card x _)
  intro x
  have s₀ : 0 < s := by linarith only [hs,P.s.up]
  have h := physical_roam g P room dt cost hs tp level sz hp hb
    (Subset.refl (ball (tor n) x (2*D))) m dn line sparse
  apply h.trans
  unfold returnLoss
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add _ le_rfl
  apply add_le_add _ le_rfl
  exact mul_le_of_le_one_right
    (div_nonneg (mul_nonneg (by norm_num) (anchor_nonneg _ _ _ _ _ hp (by positivity)))
      (Nat.cast_nonneg _)) (Law.prob_mem ..).2


end CurrentBand
end Gap

end PD3
