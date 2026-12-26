module

public import PD3.PortStorm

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

open Current
variable {d : Fin 3} {o : draw n s m} {l l' : List (Indices 3 n s m)}

def tollRate (B r : ℕ) (s p : ℝ) :=
  capacityCost B * (clockCost s p 8 + (tariff B^(1+r))^8 * allowance (tariff B^8)) +
    2*capacityCost B * clockCost s p 2

def priceRate (B r : ℕ) (s p D : ℝ) :=
  2*clockCost s p 2 + 32*(clockCost s p 2*(4/p) + tollRate B r s p * meterCost B (32*s/p) p +
    D * (8*Probe.wireLoss (32*s/p) p))

def network (B r : ℕ) (s p : ℝ) (n : ℕ) :=
  netCost B (testLevel n) r (fineLevel n) (32*s/p) (ceilingW n) p

def netSquare (d : Fin 3) (o : draw n s m) := (∑ x, sceneFlow d o x)^2

theorem toll_mean (hq : 0 ≤ chance s m) (hp : 0 < p) (b : chance s m ≤ p)
    (z : bounded n s m p)
    (a : ∀ A : ℝ, 0 ≤ A → (lot n s ρ p m).E (fun o =>
      totalTax (world n) B (testLevel n) (B^r) (fog r B p l o) A) ≤ V n * allowance A) :
    (lot n s ρ p m).E (fun o => tollCost (world n) B (testLevel n) r (fog r B p l o)
      (table n s m) o.2.1 o.2.2) ≤ V n * tollRate B r s p := by
  have g := act_moment (ρ*V n) hq hp b z 8
  have f := moment_sum (ρ*V n) hq hp b z 2
  rw [vol_eq] at g f
  have u : 0 ≤ capacityCost B := by unfold capacityCost; positivity
  simp only [tollCost,Law.add,Law.const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add g
    (mul_le_mul_of_nonneg_left (a (tariff B^8) (by positivity))
      (by positivity : 0 ≤ (tariff B^(1+r))^8))) u)
    (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 2*capacityCost B))).trans_eq ?_
  unfold tollRate
  ring

theorem payoff_mean {D : ℝ} (hs : 0 < s) (hq : 0 ≤ chance s m) (hp : 0 < p)
    (b : chance s m ≤ p) (z : bounded n s m p)
    (w : (lot n s ρ p m).E (scenePrice B k 0 d (obstacles p l)) ≤ D * V n)
    (a : ∀ A : ℝ, 0 ≤ A → (lot n s ρ p m).E (fun o =>
      totalTax (world n) B (testLevel n) (B^r) (fog r B p l o) A) ≤ V n * allowance A) :
    (lot n s ρ p m).E (payoff B r k p (ceilingW n) l d) ≤
      V n * priceRate B r s p D + 32 * (lot n s ρ p m).E (netSquare d) * network B r s p n := by
  have t := toll_mean hq hp b z a
  have f := moment_sum (ρ*V n) hq hp b z 2
  rw [vol_eq] at f
  have m₀ := meterCost_nn B (by positivity : 0 ≤ 32*s/p) hp
  have w₀ : 0 ≤ 8*Probe.wireLoss (32*s/p) p := by unfold Probe.wireLoss; positivity
  unfold payoff effort
  simp only [Law.add,Law.const_mul,Law.mul_const]
  have g := add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ 4/p))
      (mul_le_mul_of_nonneg_right t m₀)) (mul_le_mul_of_nonneg_right w w₀)
  refine (add_le_add (mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (add_le_add g le_rfl) (by norm_num : (0:ℝ) ≤ 32))).trans_eq ?_
  unfold priceRate network netSquare
  ring


theorem mesh_mean {D : ℝ}
    (g : RangeOK B (side n) (Gap.level B n)) (a : Ample B)
    (m₀ : testLevel n+r+7 ≤ Gap.level B n) (b : 16 ≤ B^r)
    (n₀ : 3 ≤ n) (end₀ : Tent.RangeEnd (side n) (lastLevel n)) (c : 2*tariff B ≤ 2^k)
    (hs : 0 < s) (hp : 0 < p) (half : p ≤ 1/2) (hq : 0 ≤ chance s m)
    (u : chance s m ≤ p) (z : bounded n s m p)
    (ord : (table n s m).order = l ++ l')
    (e : missed B r n * (stormCost s p * V n^7) ≤ 1)
    (v : (lot n s ρ p m).prob (fun o => ¬stage B r p (ceilingW n) l o) ≤ missed B r n)
    (w : (lot n s ρ p m).E (scenePrice B k 0 d (obstacles p l)) ≤ D * V n)
    (t : ∀ A : ℝ, 0 ≤ A → (lot n s ρ p m).E (fun o =>
      totalTax (world n) B (testLevel n) (B^r) (fog r B p l o) A) ≤ V n * allowance A) :
    (lot n s ρ p m).E (referenceMean (table n s m) (direction d) p) ≤
      V n * priceRate B r s p D + 32 * (lot n s ρ p m).E (netSquare d) * network B r s p n + 1 := by
  have i := storm_moment (ρ*V n) hq hp u half (f := direction d)
    (by intro i; simp [direction,ind]; split <;> norm_num) z
  rw [vol_eq] at i
  exact (outside_cost (lot n s ρ p m) (payoff_nn B r k hs hp
    (by unfold ceilingW; positivity) l d)
    (fun _ r₁ h => stopped_upper g a m₀ b n₀ end₀ c hs hp half hq ord h (supported r₁) d) v i e).trans
      (add_le_add (payoff_mean hs hq hp u z w t) le_rfl)


end Conduct
end Gap

end PD3
