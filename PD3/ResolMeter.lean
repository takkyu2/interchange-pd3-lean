module

public import PD3.ResolMotion

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


open Current.Resol

variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  {t k : ℕ} {β M : ℝ} {x y : I × X}

def roomCost (M F : ℝ) := M*(F+3)

variable {η : X → X → ℝ}

variable (u : Moving.Top N t) (p : fixedPin D C B J R q l)
  (d : rate N ≤ β)
include a v u p

variable (n : 0 ≤ M) (e : tame G M η)
include d n e

theorem near_room (x y z : I × X) (w : G.dist x.2 y.2 ≤ 1) :
    let Q := roomCost M (greenCost B j R r t K low)
    |η x.2 z.2| * D.res h β y z ≤ Q ∧
    |η x.2 z.2| * D.res h β z y ≤ Q ∧
    |η x.2 z.2| * (1 / (N:ℝ)) ≤ Q := by
  have j₁ : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt u.1
  have k := a.green_nonneg v u p
  have g := e.2 x.2 z.2 z.2
  rw [e.1,sub_zero] at g
  have l := C.triangle w (show G.dist y.2 z.2 ≤ _ from le_refl _)
  have q : |η x.2 z.2| ≤ M * ((G.dist y.2 z.2:ℝ)+1) :=
    g.trans (mul_le_mul_of_nonneg_left (by rw [add_comm]; exact_mod_cast l) n)
  have z₀ (f : ℝ) (b : 0 ≤ f) (r₀ : ((G.dist y.2 z.2:ℝ)+1) * f ≤ greenCost B j R r t K low) :
      |η x.2 z.2| * f ≤ roomCost M (greenCost B j R r t K low) := by
    rw [roomCost]
    apply (mul_le_mul_of_nonneg_right q b).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (r₀.trans (by linarith)) n
  have b := nonneg (D.bare_grounded v.active) ((rate_nonneg N).trans d) (D.events h)
  refine ⟨z₀ _ (b _ _) (a.res_decay v u p d y z),
    z₀ _ (b _ _) (by rw [C.symm]; exact a.res_decay v u p d z y),?_⟩
  rw [roomCost,← mul_div_assoc,mul_one,div_le_iff₀ j₁,mul_assoc]
  apply g.trans
  apply mul_le_mul_of_nonneg_left _ n
  have o : (G.dist x.2 z.2:ℝ) ≤ 2*N := by exact_mod_cast C.diameter x.2 z.2
  linarith only [o,j₁,mul_nonneg k j₁.le]

theorem res_enough {w : I → Bool} (b : 0 < (joint D.p).mass w)
    (x : I × X) (j₀ : β*((2:ℝ)^k)^2 ≤ 1) :
    enough D.bare D.p D.cut (D.events h) (1/N) β
      (roomCost M (greenCost B j R r t K low)) M
      (crossPrice K (greenCost B j R r t K low) / 2^k)
      (nodeValue η) (D.gateValue η) x (D.bare.perm w x) := by
  let y := D.bare.perm w x
  obtain ⟨q,b₁,b₂⟩ := v.gate_step b x n e
  refine ⟨?_,?_,a.overlap v u p d x y j₀,fun z _ => b₁ z,fun z _ => b₂ z⟩
  · intro z _
    obtain ⟨s,t,g⟩ := a.near_room v u p d n e x x z (by simp [G.self])
    exact ⟨t,s,(a.near_room v u p d n e x y z q).1,g⟩
  intro z _
  obtain ⟨s,t,g⟩ := a.near_room v u p d n e y y z (by simp [G.self])
  exact ⟨s,t,(a.near_room v u p d n e y x z (by rwa [C.symm])).2.1,g⟩

omit a v u p d n e in
theorem absolute_slope {x U V d : ℝ}
    (s : x^2 ≤ 2*U*V) (i : 0 ≤ U) (j : 0 ≤ V) :
    d * |x| ≤ U + d^2 * V := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left s (sq_nonneg d),sq_nonneg U,sq_nonneg (d^2*V)]

def slopeCost (N : ℕ) (F K M : ℝ) :=
  (64*(roomCost M F)^2 * (F+Real.log N) +
   8*(M*crossPrice K F)^2 + 4*(roomCost M F)^2)*(1+K)

omit a v u p d e n in
theorem budget_scaled (u : 0 < N) (b : 0 ≤ β) (j₀ : β*((2:ℝ)^k)^2 ≤ 1)
    (v₀ : ((D.events h).card:ℝ) ≤ (1+K)*vol X) (F : ℝ) (f₀ : 0 ≤ F) :
    let Z := Resol.budget (D.events h) β (roomCost M F) M
        (crossPrice K F / 2^k) (F + Real.log N)
    0 ≤ Z ∧ ((2:ℝ)^k)^2 * Z ≤ slopeCost N F K M * vol X := by
  have l := Real.log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast u)
  have m : 0 ≤ F + Real.log N := by positivity
  have y : β ≤ 1 := (le_mul_of_one_le_right b (one_le_pow₀
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))).trans j₀
  simp only [Resol.budget,slopeCost]
  refine ⟨by positivity,?_⟩
  rw [← mul_assoc,mul_assoc _ (1+K)]
  refine mul_le_mul ?_ v₀ (by positivity) (by positivity)
  have i : ((2:ℝ)^k)^2 * (M*(crossPrice K F / 2^k))^2 = (M*crossPrice K F)^2 := by
    rw [← mul_pow]; field_simp
  linarith only [i,mul_le_mul_of_nonneg_right j₀
    (mul_nonneg (sq_nonneg (roomCost M F)) m),
    mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (by positivity) y).trans j₀)
      (sq_nonneg (roomCost M F))]


theorem res_slope {f : I → ℝ} (h₀ : ∀ i, |f i| ≤ 1) {φ : X → ℝ}
    (j₀ : β*((2:ℝ)^k)^2 ≤ 1) (b : X → X → ℝ)
    (g : ∀ i z, f i * (φ (D.C.edge i).x - η (D.C.edge i).x z) =
      b z (D.C.edge i).y - b z (D.C.edge i).x)
    {W : ℝ} (w : 0 ≤ W)
    (dual : ∀ U, D.Idle h U → (∀ z ∈ D.cut, U z = 0) →
      (∑ x, drift D.bare D.p (GateCharge.spatial D.C₀ f) x * U x)^2 ≤ W * D.bareWork U) :
    (2:ℝ)^k * |Resol.slope D.bare D.p D.cut (D.events h) β (D.test f φ)| ≤
      (K + slopeCost N (greenCost B j R r t K low) K M) * vol X + 2*W := by
  have k₀ : 0 < N := (Nat.zero_le _).trans_lt u.1
  have nn := a.green_nonneg v u p
  have m := (rate_nonneg N).trans d
  have c := D.bare_grounded v.active
  have b₀ := budget_scaled (M := M) k₀ m j₀ v.event_volume _ nn
  have l := slope_bound c m
    (show (0:ℝ) < 1/N by positivity) n
    (show 0 ≤ roomCost M (greenCost B j R r t K low) by unfold roomCost; positivity)
    (fun z _ => a.res_log v u p d z)
    (fun _ o x => a.res_enough v u p d n e o x j₀)
    (GateCharge.spatial D.C₀ f) (D.test f φ) (fun z x => b z.2 x.2)
    (fun _ t x z _ => v.gate_gauge f φ b g t x z) w
    (dual _ (v.res_idle m e) (fun _ t => anchor_zero c m _ _ t))
  have i : 0 ≤ freshEnergy D.bare D.p (GateCharge.spatial D.C₀ f) :=
    sum_nonneg fun _ _ => (joint D.p).nonneg_E fun _ => sq_nonneg _
  refine (absolute_slope (d := 2^k) l (by positivity) b₀.1).trans ?_
  linarith only [v.actual_cost_bound f h₀,b₀.2]

end Layout
end Probe
end Gap

end PD3
