module

public import PD3.MatchScore

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Current Conduct Canopy
set_option synthInstance.maxSize 512
namespace Panel
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H K : ℕ} {x y : X}
  {L p : ℝ} {D : Probe I X} {l m : List I}
  {h : I → Bool} {u : I × X → ℝ} {z : I × X}

open Probe.Layout
variable (D : Probe I X) (f : I → ℝ) (u c : I × X → ℝ) {t : ℝ} {a : I} {δ : ℝ}

theorem realized_branch (i : I) (x : X) : realized D f (i,x) =
    D.bias f (i,x) (branch D (D.w i) (i,x)) := rfl

theorem idle_at (v : Thin D h p) (d : ¬(h a = true ∧ (D.C.edge a).Touch x)) :
    realized D f (a,x) = 0 := by
  by_contra g
  obtain ⟨_,e,b⟩ := (D.in_slit ..).mp (open_slit D v v.active g)
  exact d ⟨b,e⟩

theorem idle_earned (v : Thin D h p) (d : ¬(h a = true ∧ (D.C.edge a).Touch x)) :
    earned D f u c t (a,x) = 0 := by
  rw [earned,idle_at D f v d,mul_zero,zero_mul,add_zero]
  refine Eq.trans ?_ ((D.p a).const 0)
  refine Law.congr_on _ fun b m => ?_
  rw [branch_idle D v.active v.rates d b m,bias_self]
  ring

theorem adjust_off (v : Thin D h p) (d : a ∉ unlocked D h) : adjust D f a = 0 := by
  by_cases g : a ∈ D.locked
  · simp [adjust,GateCharge.off,g]
  have b : h a ≠ true := fun m => d ((in_unlocked D).mpr ⟨g,m⟩)
  have y : D.w a ≠ true := fun m => b (v.enabled v.active m)
  simp [adjust,ind_false y,v.rates,Flags.rates,b,Law.coin]

theorem idle_toll (v : Thin D h p) (d : h a ≠ true) :
    toll D f u c t a = 0 := by
  have h₀ : a ∉ unlocked D h := fun j => d ((in_unlocked D).mp j).2
  rw [toll,adjust_off D f v h₀,mul_zero,zero_mul,add_zero]
  exact sum_eq_zero fun x _ => idle_earned D f u c v (fun e => d e.1)

theorem idle_flow (v : Thin D h p) (d : h a ≠ true) :
    flow D f a = 0 := by
  rw [flow,neg_eq_zero]
  exact sum_eq_zero fun x _ => idle_at D f v (fun e => d e.1)

theorem toll_pair (v : Thin D h p) (a : I) :
    toll D f u c t a = earned D f u c t (a,(D.C.edge a).x) +
      earned D f u c t (a,(D.C.edge a).y) + 2 * adjust D f a * jumpAt D u a := by
  unfold toll
  rw [GateCharge.pair_sum D.C₀ (i := a) _ (fun x b =>
    idle_earned D f u c v fun y => b y.2)]
  rfl

theorem flow_pair (v : Thin D h p) (a : I) :
    flow D f a = -(realized D f (a,(D.C.edge a).x) + realized D f (a,(D.C.edge a).y)) := by
  unfold flow
  rw [GateCharge.pair_sum D.C₀ (i := a) _ (fun x b =>
    idle_at D f v fun y => b y.2)]
  rfl

theorem adjust_le (b : ∀ i, |f i| ≤ 1) (a : I) : |adjust D f a| ≤ 1 := by
  unfold adjust
  rw [abs_mul]
  have x := (D.p a).bool_norm
  have y := (D.p a).nonneg true
  have z := (D.p a).nonneg false
  obtain ⟨i,j⟩ := ind_mem (D.w a = true)
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ?_
  · rw [abs_le]; constructor <;> linarith
  unfold GateCharge.off
  split
  · norm_num
  exact b a

theorem bias_le (b : ∀ i, |f i| ≤ 1) (z y : I × X) : |D.bias f z y| ≤ 1 := by
  unfold Probe.bias mask
  split
  · norm_num
  exact (D.spatial_bound f _ _).trans (b z.1)

theorem realized_le (b : ∀ i, |f i| ≤ 1) (z : I × X) : |realized D f z| ≤ 1 :=
  bias_le D f b z _

theorem flow_le (v : Thin D h p) (b : ∀ i, |f i| ≤ 1) (i : I) : |flow D f i| ≤ 2 := by
  rw [flow_pair D f v,abs_neg]
  exact (abs_add_le ..).trans (by
    linarith [realized_le D f b (i,(D.C.edge i).x),realized_le D f b (i,(D.C.edge i).y)])

end Panel
end Gap.Sync

end PD3
