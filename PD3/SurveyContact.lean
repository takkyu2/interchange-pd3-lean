module

public import PD3.SurveyLayout

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Survey
open Current Current.Damped Probe
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Survey I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}

variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (u : I × X → ℝ) {z : I × X}

include a v in
theorem attach (n : ℕ) (live : D.truePerm^[n] z ∉ D.hiddenRows)
    (b : ¬ blocked C B J R (D.cloud G R q l) (D.truePerm^[n] z).2)
    (d : ∀ i ≤ n, G.dist z.2 (D.truePerm^[i] z).2 ≤ 2*r+1) :
    (u z - D.potentialAt u (s z.2))^2 ≤ D.expense G B j R r l u z.2 := by
  let w := D.truePerm^[n] z
  obtain ⟨y,m,k,_,e,p⟩ := D.safe_leg C a.scales a.positive v.edges b live
  have d₁ := a.inner
  have d₂ := a.outer
  have c := d n le_rfl
  have v₁ := D.local_path u (x := z.2) (G := G) (z := z) (r := 4*r) (n := n)
    fun i hi => (d i hi.le).trans (by omega)
  have v₂ := D.local_path u (x := z.2) (G := G) (z := (D.i₀,y)) (r := 4*r) (n := k)
    fun i hi => (C.triangle c (p i hi.le)).trans (by omega)
  rw [e,abs_sub_comm] at v₂
  have f : ¬blocked C B J R (D.holes l) w.2 :=
    fun g => b (blocked_mono C (D.cloud_large ..) g)
  have v₃ := link C (D.potentialAt u) a.scales a.ample a.lev a.fits a.inner
    (port_mono C (a.chosen z.2) (G.self _).le (by omega)) (c.trans (by omega)) f m
      (show G.dist w.2 y ≤ R from p 0 (Nat.zero_le _))
  rw [sub_sq_comm] at v₃
  have p₁ := pow_le_pow_left₀ (abs_nonneg _) v₁ 2
  have p₂ := pow_le_pow_left₀ (abs_nonneg _) v₂ 2
  rw [sq_abs] at p₁ p₂
  change (D.potentialAt u y - u w)^2 ≤ _ at p₂
  change (u w - u z)^2 ≤ _ at p₁
  unfold expense
  linarith only [three_sq (u z) (D.potentialAt u (s z.2)) (u w) (D.potentialAt u y),
    p₁,p₂,v₃]

include a v in
theorem direct (t : z ∉ D.hiddenRows)
    (b : ¬blocked C B J R (D.cloud G R q l) z.2) :
    (u z - D.potentialAt u (s z.2))^2 ≤ D.expense G B j R r l u z.2 := by
  apply a.attach v u 0 t b
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  exact (G.self z.2).trans_le (Nat.zero_le _)

/-- A first entrance into a revealed row after travelling only inside
the local ball. Such an entrance must be at a specified starting pin. -/
def EndsHere (D : Survey I X) (G : Ground X) (r : ℕ) (z : I × X) :=
  ∃ n : ℕ, D.truePerm^[n] z ∈ D.chosen ∧ ∀ i ≤ n, G.dist z.2 (D.truePerm^[i] z).2 ≤ 4*r

include a v in
include a v in
theorem leaving (t : z ∉ D.hiddenRows)
    (far : ¬ EndsHere D G r z)
    (e : ∃ n, 2*r < G.dist z.2 (D.truePerm^[n] z).2) :
    (u z - D.potentialAt u (s z.2))^2 ≤ D.expense G B j R r l u z.2 := by
  let n := Nat.find e
  let f := fun i => (D.truePerm^[i] z).2
  have d (x : X) (i : ℕ) :
      G.dist x (f i) ≤ G.dist x (f (i+1))+1 ∧ G.dist x (f (i+1)) ≤ G.dist x (f i)+1 := by
    unfold f
    rw [iterate_succ_apply']
    exact D.true_step v.edges _ x
  have c := span_list C f d n (r := r) (Nat.find_spec e)
  obtain ⟨x,hx,_,b⟩ := a.avoid _ c (f 0) (mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩)
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  have h (i : ℕ) (hi : i ≤ k) : G.dist z.2 (D.truePerm^[i] z).2 ≤ 2*r+1 := by
    have m := mem_range.mp hk
    cases i with
    | zero => exact (G.self z.2).trans_le (Nat.zero_le _)
    | succ i =>
      have g : G.dist z.2 (f i) ≤ 2*r := Nat.le_of_not_gt (Nat.find_min e (show i < n by omega))
      exact (d z.2 i).2.trans (by omega)
  have f₁ (i : ℕ) (hi : i ≤ k) : D.truePerm^[i] z ∉ D.hiddenRows := by
    induction i with
    | zero => exact t
    | succ i ih =>
      intro p
      rw [iterate_succ_apply'] at p
      have u₀ := D.entering (ih (by omega)) p
      rw [← iterate_succ_apply' D.truePerm] at u₀
      have := a.inner
      have := a.outer
      exact far ⟨i+1,u₀,fun y e => (h y (e.trans hi)).trans (by omega)⟩
  exact a.attach v u k (f₁ k le_rfl) b h

end Layout

end Survey
end Gap

end PD3
