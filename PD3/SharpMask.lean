module

public import PD3.PrefixSurvey
public import PD3.QuickEscape
public import PD3.ObservationBudget

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap
namespace Wind
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (S : Schedule I X) (p : I → Law Bool)
  {A U : Finset X} {x : X} {M : ℕ} {w : I → Bool}
  {G : Ground X} {N B J j R r d t : ℕ} (Z : Chart 3 N G)
  {K low q s δ : ℝ} {l tail : List I}
open Probe.Layout

def visible (B J R r : ℕ) (q : ℝ) (l : List I)
    (x : X) (A : Finset X) (w : I → Bool) :=
  Frequent G r r (blocked Z B J R
    ((Survey.mk (Probe.mk S p A univ x w) {root S x}).cloud G R q l))

theorem prefix_visible (D : Probe I X) (e : D.z ∉ D.P)
    (c : visible D.C p Z B J R r q l D.x D.A D.w) :
    Frequent G r r (blocked Z B J R (D.prefixSurvey.cloud G R q l)) := by
  let E := Survey.mk (Probe.mk D.C p D.A univ D.x D.w) {D.y}
  have a : E.chosen = {D.y} :=
    inter_eq_right.mpr (singleton_subset_iff.mpr (start ..))
  have rows : D.prefixSurvey.hiddenRows ⊆ E.hiddenRows := by
    rw [D.prefix_read e,Survey.hiddenRows,a]
    change Current.readSet D.truePerm D.P D.Q D.y ⊆ Current.screen D.truePerm D.P {D.y}
    intro z hz
    rcases mem_union.mp hz with k|k
    · exact mem_union_left _ k
    exact Current.screen_inputs (mem_singleton_self _)
      (Current.inputs_subset (show D.P ⊆ D.Q from subset_union_left) (start ..) k)
  have cl : D.prefixSurvey.cloud G R q l ⊆ E.cloud G R q l := by
    apply union_subset_union _ (Subset.refl _)
    intro y b
    exact (in_slice ..).mpr (rows ((in_slice ..).mp b))
  intro T e u hu
  obtain ⟨y,a,b,c⟩ := c T e u hu
  exact ⟨y,a,b,fun k => c (blocked_mono Z cl k)⟩

theorem masked_roam (A : Finset X) (h : I → Bool)
    (g : Probe.proper N B J j R r q) (top : Moving.Top N t)
    (ord : S.order = l ++ tail) (ed : ∀ i, S.edge i ∈ G.edges)
    (kp : 0 ≤ K) (p₀ : 0 < low) (p₁ : low ≤ 1/2)
    (b : ball G x (2*d) ⊆ U) {F : Finset X} (f : Spans G d F)
    (y : F.Nonempty) (a : F ⊆ A) (m : r ≤ d) (dn : d ≤ N) (pos : 0 < d) :
    (joint (Flags.rates low h)).prob (fun w => roam x U M (S.spatial w) ∧
      Disjoint (orbitIn univ (S.spatial w) x) A) ≤
    (8 * anchorLoss B j R r t K low / d) *
      (joint (Flags.rates low h)).prob (fun w => roam x U M (S.spatial w)) +
      (joint (Flags.rates low h)).prob (fun w => ¬visible S p Z B J R r q l x A w) +
      ind (¬Flags.Complete S G l K h) := by
  let v := Flags.rates low h
  let c := 8 * anchorLoss B j R r t K low / d
  have cp : 0 ≤ c := div_nonneg
    (mul_nonneg (by norm_num) (anchor_nonneg _ _ _ _ _ p₀ kp)) (by positivity)
  by_cases ok : Flags.Complete S G l K h
  case neg =>
    rw [ind_true ok]
    exact (Law.prob_mem ..).2.trans (le_add_of_nonneg_left
      (add_nonneg (mul_nonneg cp (Law.prob_mem ..).1) (Law.prob_mem ..).1))
  rw [ind_false (not_not.mpr ok),add_zero]
  unfold Law.prob
  rw [
    ← Law.const_mul,← Law.add]
  have ux := b (mem_ball.mpr ((G.self x).trans_le (Nat.zero_le _)))
  refine (quick_bound S v A M ux).trans ((joint v).mono_on ?_)
  intro w hw
  let D := Probe.mk S v A U x w
  have z := mul_nonneg cp (ind_mem (roam x U M (S.spatial w))).1
  by_cases u : quick S x A U M w
  case neg =>
    rw [ind_false u,zero_mul]
    exact add_nonneg z (ind_mem _).1
  rw [ind_true u,one_mul,ind_true (quick_roam S u),mul_one]
  by_cases c₀ : visible S p Z B J R r q l x A w
  case neg =>
    rw [ind_true c₀]
    exact (D.h_unit hw D.z).2.trans (le_add_of_nonneg_left cp)
  have win : D.prefixSurvey.Window G l h K low :=
    ⟨⟨hw,rfl,p₀,p₁,kp,ok,⟨tail,ord⟩,ed⟩⟩
  obtain ⟨g₀,g₁,g₂,g₃,g₄,g₅,g₆⟩ := g
  obtain ⟨s,L⟩ := D.prefixSurvey.layout_exists Z g₀ g₁ g₂ g₃ g₄ g₅ g₆
    (prefix_visible p Z D u.2.1 c₀)
  refine le_add_of_le_of_nonneg ((le_div_iff₀' (by positivity : (0:ℝ) < d)).mpr ?_)
    (ind_mem _).1
  exact D.sharp_exit u.2.1 u.1 L win top b f y a m dn

end Wind
end Gap

end PD3
