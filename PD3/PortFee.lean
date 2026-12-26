module

public import PD3.PortFourth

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

open Wind CurrentBand Slots MeshLift
set_option synthInstance.maxSize 512
variable {n m h : ℕ} {s q t ρ M : ℝ}

variable {ε z y : ℝ}

theorem fee_scale (B k h : ℕ) (x y z V : ℝ) :
    normFee B k h (x*V) (V*y) (V*z) = normFee B k h x y z * V := by
  unfold normFee
  ring

theorem fee_low (B k : ℕ) (y z : ℝ) (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ h in atTop, normFee B k h δ y z < ε := by
  let c := 11000000000 * (2*(1+64^k)) * (16*compareCost B)
  have v : 0 ≤ c := by unfold c compareCost capacityCost; positivity
  let δ := ε/(c+1)
  have u : 0 < δ := by unfold δ; positivity
  have l : 11000000000 * (2*(1+64^k) * δ + 0) * (16*compareCost B) < ε := by
    have k' := mul_lt_mul_of_pos_left (show c < c + 1 by linarith) u
    rw [show δ*(c+1) = ε by unfold δ; field_simp] at k'
    unfold c at k'
    linarith only [k']
  have a := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_div_atTop
    (2*(131^3*y+z))
  exact ⟨δ,u,(((a.const_add (2*(1+64^k)*δ)).const_mul
    11000000000).mul_const (16*compareCost B)).eventually (gt_mem_nhds l)⟩

theorem fee_bound (hs : 0 < s) (d : Fin 3)
    (x : ℝ) (a : (∑ i ∈ Ico h (lastLevel n+1), (i+1:ℝ)^(k+2)*
      CurrentBand.average d (∅ : Finset (Point 3 n)) s ρ (2^i)) ≤ x*V n) :
    fixedFee B k h n s ρ d ≤ normFee B k h x (rareLimit (tariff B)) (16*clockMom s 4)*V n := by
  rw [← fee_scale]
  exact fee_mono a le_rfl (middle_four hs n ρ d).2

theorem bill_tail :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, ∃ q : ℕ, ∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop,
    ∀ r : ℕ, 0 < r → ∀ᶠ n in atTop, ∀ ρ : ℝ,
      logSide n^q ≤ ρ*V n → ρ ∈ Set.Icc 0 1 → ρ^r*sideR n ≤ 1 →
      ∀ᶠ m in atTop, ∀ d : Fin 3, bill B k h n s ρ d m ≤ ε*V n := by
  filter_upwards [pure_tails,eventually_gt_atTop 0] with s t hs
  intro k
  obtain ⟨q,u⟩ := t (k+2)
  refine ⟨q,?_⟩
  intro B ε e
  obtain ⟨δ,p,a⟩ := fee_low B k (rareLimit (tariff B)) (16*clockMom s 4) e
  filter_upwards [a,u δ p] with h b c
  intro r hr
  filter_upwards [c r hr] with n v
  intro ρ l f z
  apply eventually_all.mpr
  intro d
  have g := (fee_bound (B := B) hs d δ (v _ l f z d)).trans_lt
    (mul_lt_mul_of_pos_right b (V_pos n))
  exact (bill_limit hs B k h n ρ d).eventually (ge_mem_nhds g)


theorem bill_total :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, ∃ q : ℕ, ∀ B : ℕ, ∃ D : ℝ, 0 < D ∧
    ∀ r : ℕ, 0 < r → ∀ᶠ n in atTop, ∀ ρ : ℝ,
      logSide n^q ≤ ρ*V n → ρ ∈ Set.Icc 0 1 → ρ^r*sideR n ≤ 1 →
      ∀ᶠ m in atTop, ∀ d : Fin 3, bill B k 0 n s ρ d m ≤ D*V n := by
  filter_upwards [pure_sum,eventually_gt_atTop 0] with s t hs
  intro k
  obtain ⟨q,u,_,v⟩ := t (k+2)
  refine ⟨q,?_⟩
  intro B
  let z := normFee B k 0 u (rareLimit (tariff B)) (16*clockMom s 4)
  refine ⟨|z|+1,by positivity,?_⟩
  intro r e
  filter_upwards [v r e] with n f
  intro ρ l a y
  apply eventually_all.mpr
  intro d
  have g := fee_bound (B := B) (h := 0) (k := k) (ρ := ρ) (n := n) hs d u
    (by rw [Nat.Ico_zero_eq_range]; exact f _ l a y d)
  exact (bill_limit hs B k 0 n ρ d).eventually (ge_mem_nhds (g.trans_lt
    (mul_lt_mul_of_pos_right (by linarith [le_abs_self z] : z < |z|+1) (V_pos n))))

abbrev lot (n : ℕ) (s ρ p : ℝ) (m : ℕ) :=
  experiment (Indices 3 n s m) (Point 3 n) (ρ*V n) (chance s m) p

def sceneFlow (d : Fin 3) (o : draw n s m) : Point 3 n → ℝ :=
  raw d (n := n) (s := s) (m := m) (o.1,o.2.2)

def scenePrice (B k h : ℕ) (d : Fin 3)
    (O : draw n s m → Finset (Point 3 n)) (o : draw n s m) :=
  testPrice (world n) B (testLevel n) k h (lastLevel n) (O o) (sceneFlow d o)

theorem scene_identity (hs : 0 < s)
    (l : 0 ≤ chance s m) (hp : 0 < p) (z : chance s m ≤ p) (u : p ≤ 1)
    (F : (Point 3 n → ℝ) → ℝ) (d : Fin 3) (ρ : ℝ) :
    ((lot n s ρ p m).E fun o => F (sceneFlow d o)) =
      (rateLaw (Point 3 n) (gates n s m) (ρ*V n)).E (fun o => F (raw d o)) :=
  marginal l hp z u (gates n s m) (equal_rate hs _ _) (ρ*V n) (fun o => F (raw d o))



theorem scene_bill (hs : 0 < s) (l : 0 ≤ chance s m) (hp : 0 < p) (z : chance s m ≤ p)
    (u : p ≤ 1) (O : draw n s m → Finset (Point 3 n))
    (c : ((lot n s ρ p m).E fun o =>
      ∑ x, rare (world n) B (testLevel n) 16 (O o) x (tariff B) ^ 2) ≤
      V n*rareLimit (tariff B)) (d : Fin 3) (k h : ℕ) :
    (lot n s ρ p m).E (scenePrice B k h d O) ≤ bill B k h n s ρ d m := by
  let μ := lot n s ρ p m
  have t (i : ℕ) :
      (μ.E fun o => Tent.band (tor n) (sceneFlow d o) (2^i)) =
        middleBand n s ρ d (2^i) m :=
    scene_identity hs l hp z u (fun F => Tent.band (tor n) F (2^i)) d ρ
  have w : (μ.E fun o => ∑ x, sceneFlow d o x ^ 4) = middleFourth n s ρ d m :=
    scene_identity hs l hp z u fourth d ρ
  have v := fee_mono (B := B) (k := k) (h := h) (le_refl (∑ i ∈ Ico h (lastLevel n+1),
    (i+1:ℝ)^(k+2)*middleBand n s ρ d (2^i) m)) c (le_refl (middleFourth n s ρ d m))
  unfold μ at t w
  unfold scenePrice
  simp only [testPrice,Tent.tailPrice,Tent.highCost,
    div_eq_mul_inv,Law.mul_const,Law.const_mul,Law.add]
  rw [Law.sum _ (Ico h (lastLevel n+1)) (fun i o => (i+1:ℝ)^(k+2)*
    Tent.band (tor n) (sceneFlow d o) (2^i))]
  simp only [Law.const_mul,t,w]
  exact v


end Conduct
end Gap

end PD3
