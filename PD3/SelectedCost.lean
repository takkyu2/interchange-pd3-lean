module

public import PD3.SelectedLoss

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (good : (G → Bool) → Prop)

variable (g : S → S → ℝ) (w : G → Bool)

def measured :=
  deadFlow c P g w ^ 2 + deadSquares c P g w + arcSum (c.perm w) P g

def rateCost :=
  3 * refEnergy c p P g w + 2 * residualTrace c p P g (dead (c.perm w) P) w ^ 2

def selectedCost :=
  let J := selected c p P good (dead (c.perm w) P) w
  J * rateCost c p P g w + 5 * lost c p P good g w ^ 2 +
    (1-J) * arcSum (c.perm w) P g

theorem rate_cost_eq :
    selected c p P good (dead (c.perm w) P) w * rateCost c p P g w =
    3 * reference c p P (selected c p P good) (fun _ _ => g) w +
    2 * refFlow c p P (selected c p P good) g w ^ 2 := by
  by_cases a : Accept c p P good (dead (c.perm w) P) w <;>
    simp [selected,a,rateCost,reference,refFlow,refEnergy]

theorem arc_restore :
    (1-selected c p P good (dead (c.perm w) P) w) * arcSum (c.perm w) P g =
      arcSum (c.perm w) P g - liveCost c P (selected c p P good) (fun _ _ => g) w := by
  unfold liveCost
  rw [sub_mul,one_mul]

variable {c g}

/-- Simultaneous estimate without conditioning the actual law on good
geometry. The two errors involve actual currents only. -/
theorem selected_estimate (a : Conserved c g) :
    (joint p).E (measured c P g) ≤ (joint p).E (selectedCost c p P good g) := by
  let J := selected c p P good
  let F := fun (_ : Finset S) (_ : G → Bool) => g
  have e := selected_within c p P good
  have ok (U w) (_ : Published (c.perm w) P U) (n : J U w ≠ 0) :
      Grounded (freeze c (exposed c U) w) p (P ∪ U) :=
    Accept.grounded (good := good) (of_not_not fun h => n (ind_false h))
  have u := exposure_identity (g := F) e (fun _ _ _ => rfl) (p := p) (P := P)
    (fun U w b h => ⟨ok U w b h,a.masked U w⟩)
  have r := signed_bound a e ok (fun _ => 0) (fun _ => le_rfl)
  have b := (joint p).mono (lost_price c p P good g)
  have d := (joint p).mono (lost_cross c p P good g)
  have f := (joint p).congr (price_restore c p P good g)
  have ll : 0 ≤ (joint p).E (liveCost c P J F) :=
    (joint p).nonneg_E (fun _ => mul_nonneg (ind_mem _).1
      (sum_nonneg fun _ _ => sq_nonneg _))
  have tt : 0 ≤ (joint p).E (oneCost c P J F) :=
    (joint p).nonneg_E (fun _ => sum_nonneg fun _ _ =>
      mul_nonneg (ind_mem _).1 (sq_nonneg _))
  unfold selectedCost measured
  simp only [J,F,rate_cost_eq,arc_restore,zero_mul,add_zero,Law.add,Law.sub,Law.const_mul]
    at u r d f ll tt ⊢
  linarith only [u,r,b,d,f,ll,tt]

end Current

end PD3
