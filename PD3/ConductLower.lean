module

public import PD3.ConductWall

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

open Current Probe
variable {p K ε : ℝ} {h w : I → Bool} {l m : List I} {S : Schedule I X} {a : I → ℝ}
  {U : Finset X} {τ : Equiv.Perm X} {u : X → X → ℝ}
open Wind
variable {q s d M t : ℝ} (P : I → Law Bool)

def floorRate (B : ℕ) (K p : ℝ) := 1/(4*allowance (tariff B))/(4*(1+lowerCost B K p))

theorem floor_pos (B : ℕ) (t : 0 ≤ K) (r : 0 < p) : 0 < floorRate B K p := by
  have x := lowerCost_nn B t r
  have y := allowance_pos (show 0 ≤ tariff B by unfold tariff; positivity)
  unfold floorRate
  positivity

theorem average_lower {Ω : Type} [Fintype Ω] (μ : Law Ω) (H : Ω → Prop) (T F : Ω → ℝ)
    {v : ℝ} (v₀ : 0 ≤ v) (t : 0 ≤ K) (r : 0 < p)
    (t₀ : ∀ ω, 0 ≤ T ω) (f₀ : ∀ ω, 0 ≤ F ω)
    (h : μ.prob (fun ω => ¬H ω) ≤ 1/2) (b : μ.E T ≤ v*allowance (tariff B))
    (z : ∀ ω, 0 < μ.mass ω → H ω → ∀ ε : ℝ, ε*v ≤ ε^2*T ω + lowerCost B K p*F ω) :
    floorRate B K p*v ≤ μ.E F := by
  have x := lowerCost_nn B t r
  have y := allowance_pos (show 0 ≤ tariff B by unfold tariff; positivity)
  let a := 1/(4*allowance (tariff B))
  have c : 0 < a := by unfold a; positivity
  have w : a*v ≤ a^2*μ.E T + lowerCost B K p*μ.E F + a*v*μ.prob (fun ω => ¬H ω) := by
    rw [Law.prob,← Law.const_mul,← Law.const_mul,← Law.const_mul,← Law.add,← Law.add]
    nth_rw 1 [← μ.const (a*v)]
    refine μ.mono_on fun ω e => ?_
    by_cases k : H ω
    · exact (z ω e k a).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (ind_mem _).1))
    rw [ind_true k,mul_one]
    exact le_add_of_nonneg_left (add_nonneg (mul_nonneg (sq_nonneg _) (t₀ ω)) (mul_nonneg x (f₀ ω)))
  have z₁ : a^2*(v*allowance (tariff B)) = a*v/4 := by
    unfold a
    field_simp
  have z₂ := mul_le_mul_of_nonneg_left b (sq_nonneg a)
  rw [z₁] at z₂
  unfold floorRate
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 4*(1+lowerCost B K p))).mpr
  change a*v ≤ _
  linarith only [w,z₂,mul_le_mul_of_nonneg_left h (mul_nonneg c.le v₀),μ.nonneg_E f₀]

def referenceMean (S : Schedule I X) (a : I → ℝ) (p : ℝ) (o : Scene I X) :=
  refEnergy S.circuit.wiring (Flags.rates p o.2.1) (face S.circuit.first o.1)
    (GateCharge.spatial S.circuit a) o.2.2

theorem reference_nn (o : Scene I X) : 0 ≤ referenceMean S a p o := by
  unfold referenceMean refEnergy remaining Current.energy freshEnergy
  exact sum_nonneg fun _ _ => Law.nonneg_E _ fun _ => sq_nonneg _

theorem supported {o : Scene I X} (e : 0 < (experiment I X M q p).mass o) :
    0 < (joint (Flags.rates p o.2.1)).mass o.2.2 := by
  refine lt_of_le_of_ne (Law.nonneg ..) fun k => ?_
  apply e.ne
  simp [experiment,Law.pair,flags,← k]

variable [Nonempty X]

include C in
theorem reference_lower (g : RangeOK B N J) (A : Levels) (room : Room A J k) (f : 2 ≤ t)
    (dt : A.δ = 1/t^104) (cap : capacity A j ≤ M) (hv : M ≤ vol X)
    (hq : 0 ≤ q) (hp : 0 < p) (b : q ≤ p) (c : p ≤ 1/2)
    (e : ∀ i, S.edge i ∈ G.edges) (un : ∀ i, (P i).mass true = q)
    (one : (S.circuit.deck P).OnePoint A (Sparse G B 2))
    (D W : List (List I)) (l₀ : ∀ i ∈ D, G.Sweep S.edge i)
    (o : S.order = D.flatten) (w : ∀ i ∈ W, G.Sweep S.edge i)
    (n : S.order = W.flatten ++ m) (hs : D.length*q ≤ s) (hd : d ≤ W.length*q)
    (tiny : 8*(W.length*q) ≤ (localRate t ^2)^12)
    (low : Real.exp (-(32*s/p)/2)+8*Real.exp (-(d/p)/2) ≤ (localRate t ^2)^12)
    (amp : Ample B) (room₀ : j+6 ≤ J)
    (price : priceFactor B * (16:ℝ)^3 * ((1/t)^90)^6 ≤ 1/2)
    (risk : depthCost B 16 N j 1 ≤ 1/2)
    (y : ∀ x i, G.dist x (S.circuit.edge i).x ≤ reach B j →
      u x (S.circuit.edge i).y-u x (S.circuit.edge i).x = a i)
    (shift : ∀ x, G.dist x (τ x) ≤ 1)
    (inc : ∀ x z, G.dist (τ x) z ≤ scale B j + 16 → u x z = 1+u (τ x) z) :
    floorRate B (32*s/p) p * vol X ≤ (experiment I X M q p).E (referenceMean S a p) := by
  let μ := experiment I X M q p
  let O₁ (o : Scene I X) := walls G S W.flatten (32*s/p) o.1 o.2.1 o.2.2
  have a₁ : 0 ≤ tariff B := by unfold tariff; positivity
  have s₁ := le_trans (by positivity : 0 ≤ (D.length:ℝ)*q) hs
  have b₁ : 0 < B := by linarith [g.base]
  have k₁ : 0 ≤ 32*s/p := by positivity
  have w₁ := walls_price C P g A room f dt cap hv hq hp b c e un one D W l₀ o w n hs hd tiny low
  have h : priceFactor B * ((16:ℕ):ℝ)^3 * ((1/t)^90)^6 ≤ 1/2 := by simpa only [Nat.cast_ofNat] using price
  refine average_lower μ (fun o => covered C B J 16 j (O₁ o))
    (fun o => totalTax C B j 16 (O₁ o) (tariff B)) _ (vol_pos X).le k₁ hp
    (fun _ => total_nn C a₁) reference_nn ?_ ?_ ?_
  · exact (covered_risk C μ O₁ g (by decide) (by omega : j ≤ J)
      (reach_room g room₀).1 h w₁).trans risk
  · exact total_mean C μ O₁ b₁ (by decide) a₁ h w₁
  intro ω hh v ε
  exact covered_bound C g amp room₀ v hp c k₁ n y shift inc (supported hh) ε

end Conduct
end Gap

end PD3
