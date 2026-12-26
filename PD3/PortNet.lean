module

public import PD3.PortFresh

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

open Current
variable (D : Probe I X) {ψ : X → X} {Z : Finset X} {l m : List I}
  {h : I → Bool} {K q : ℝ} {u : I × X → ℝ} {z : I × X}

open Probe.Layout
variable {Y : Finset (I × X)} {f : I → ℝ} {η : X → ℕ}

variable {t τ : ℕ}

theorem full_turn (f : I → ℝ) :
    (∑ z ∈ D.unmarkedᶜ, stepCharge D f z) = -(∑ x, D.current f x) := by
  rw [D.uniform_eq]
  apply eq_neg_of_add_eq_zero_left
  change (∑ z ∈ D.unmarkedᶜ, stepCharge D f z) + (∑ z ∈ D.unmarked, stepCharge D f z) = 0
  rw [add_comm,sum_add_sum_compl]
  exact GateCharge.total_zero D.C₀ 0 f D.w

theorem charged_loop (f : I → ℝ) (net : ∑ x, D.current f x ≠ 0) :
    ∃ Y, Cycle D.truePerm Y ∧ (∑ z ∈ Y, stepCharge D f z) ≠ 0 ∧ Y ⊆ D.unmarkedᶜ := by
  have z : ∑ t ∈ D.unmarkedᶜ, stepCharge D f t ≠ 0 := by rw [full_turn]; simpa
  rw [opposite_loops,← internal_sum] at z
  obtain ⟨Y,hY,c⟩ := exists_ne_zero_of_sum_ne_zero z
  obtain ⟨y,a⟩ := internal_iff.mp hY
  exact ⟨Y,a,c,by rwa [opposite_loops]⟩

theorem touches (t : Cycle D.truePerm Y) (y : Y ⊆ D.unmarkedᶜ) :
    ∃ z ∈ Y, z ∈ D.cut := by
  obtain ⟨z,hz⟩ := t.2.1
  have d := mem_compl.mp (y hz)
  obtain ⟨m,a⟩ := (not_not.mp (mt mem_dead.mpr d) : Live D.truePerm D.P z)
  have c : D.truePerm^[m+1] z ∈ D.P := by rwa [iterate_succ_apply]
  have e (n) : D.truePerm^[n] z ∈ Y := by
    induction n with
    | zero => exact hz
    | succ n ih => rw [iterate_succ_apply',t.1]; exact ih
  exact ⟨_,e _,mem_union_left _ c⟩

theorem potential_pin (g : RangeOK B N J) (a : Ample B) (m₀ : j+1+r+4 ≤ J)
    (b : 16 ≤ B^r) (hq : 0 ≤ q) (edges : ∀ i, D.C.edge i ∈ G.edges)
    (v : routes C D B J j r l K q h ψ η)
    (sec : D.Sectioned G N f) (u : I × X → ℝ)
    (stop : ∀ z ∈ D.cut, u z = 0) (net : ∑ x, D.current f x ≠ 0) :
    ∃ x, D.potentialAt u (ψ x) ^ 2 ≤ localTravel D G B r l K h η u x := by
  obtain ⟨Y,c,d,y⟩ := charged_loop D f net
  obtain ⟨w,t,p⟩ := touches D c y
  have m : η w.2 + 1+r + 4 ≤ J := by have := (v w.2).1; omega
  have z : ∃ l₀, visitFree C B J (B^r) (canopy D G l K q (B^r) h) (D.truePerm^[l₀] w) := by
    by_contra h₀
    refine d (zero_turn C D edges sec c.1 w (L := 2*width B (B^r) (η w.2)+1) ?_ ?_)
    · have t₀ := g.atScale m
      have s := scale_fit g.base (η w.2+1+r)
      rw [ray_scale] at s
      have := grow_width g.base (B^r) (η w.2)
      omega
    intro u hu
    obtain ⟨n,rfl⟩ := Probe.Layout.escaped c t hu
    exact trapped C D edges (v w.2).2.1 h₀ n
  have q := approach C D g a m b rfl hq edges (v w.2).2.1 (mem_compl.mp (y t))
    (show G.dist w.2 w.2 ≤ 1 by simp [G.self]) z u
  rw [stop _ p,zero_sub,neg_sq] at q
  exact ⟨_,q⟩


variable {M : ℝ}

include C in
theorem pin_height (g : RangeOK B N J) (m₀ : i ≤ j)
    (v : Thin D h p) (idle : D.Idle h u) (w : ∀ y, weight D.C h y ≤ M)
    (x : X) :
    D.nearby u G (reach B i) x ^ 2 ≤ (size (reach B j)*M/p)*D.bareWork u := by
  have b : 0 < B := by linarith [g.base]
  have z : 0 ≤ M := zero_le_one.trans ((one_weight ..).trans (w x))
  have e : ((ball G x (reach B i)).card:ℝ) ≤ size (reach B j) := by
    unfold size
    exact_mod_cast (C.ball_card x _).trans
      (Nat.pow_le_pow_left (by have := reach_mono b m₀; omega) _)
  have y : localSum G B i (weight D.C h) x ≤ size (reach B j)*M := by
    refine (sum_le_card_nsmul _ _ M fun i _ => w i).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right e z
  have t : localSum G B i (D.bill u) x ≤ D.bareWork u := by
    rw [← D.bill_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => D.bill_nonneg u _)
  have hp := v.positive
  exact (meter_bound D G B i v u idle x).trans
    (mul_le_mul (div_le_div_of_nonneg_right y hp.le) t
      (sum_nonneg fun y _ => D.bill_nonneg u _) (by unfold size; positivity))



def hubCost (B j : ℕ) (K M p : ℝ) :=
  12*(size (reach B j)*M/p + 16*pathFactor B^2 * (8*Probe.wireLoss K p))

theorem hub_nn (B j : ℕ) (kn : 0 ≤ K) (mn : 0 ≤ M) (z : 0 < p) : 0 ≤ hubCost B j K M p := by
  unfold hubCost size Probe.wireLoss
  positivity

include C in
theorem hub (g : RangeOK B N J) (m₀ : i ≤ j)
    (v : Thin D h p) (idle : D.Idle h u) (w : ∀ y, weight D.C h y ≤ M)
    (kn : 0 ≤ K) (o : D.C.order = l ++ m) (x : X) :
    travel D G B i (barriers D G l K h) u x ≤ hubCost B j K M p * D.bareWork u := by
  have c (O : Finset X) (f : X → ℝ) :
      Grid.charge G O f x (reach B i) ≤ G.energy O f :=
    sum_le_sum fun e _ => mul_le_of_le_one_left (e.cost_nonneg ..) (ind_mem _).2
  have y := (c _ _).trans (v.wire_grid u kn o idle)
  unfold travel hubCost street
  rw [mul_assoc 12 _ (D.bareWork u),add_mul, mul_assoc (16*pathFactor B^2)]
  exact mul_le_mul_of_nonneg_left (add_le_add (pin_height C D g m₀ v idle w x)
    (mul_le_mul_of_nonneg_left y (by positivity))) (by norm_num)


end Conduct
end Gap

end PD3
