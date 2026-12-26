module

public import PD3.PortOverlap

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

variable {E : Bond X → ℝ} {u : X → X → ℝ} {τ : Equiv.Perm X}

theorem reach_mono (b : 0 < B) (l : i ≤ j) : reach B i ≤ reach B j := by
  have h := width_mono b 16 l
  unfold reach radius scale
  have := Nat.mul_le_mul_left (30000*B) (Nat.pow_le_pow_right b (Nat.add_le_add_right l 4))
  omega

theorem edge_price (g : RangeOK B N J) (a : Ample B) (l : j+6 ≤ J)
    (h : ∀ e ∈ G.edges, 0 ≤ E e)
    (k : ∀ x, ∀ e ∈ G.edges, G.dist x e.x ≤ reach B j → e.cost O (u x) ≤ E e)
    (d : G.dist x y ≤ 1) {w z : X} (px : port C B J 16 (scale B i) O x w)
    (py : port C B J 16 (scale B i) O y z) (ij : i ≤ j)
    (q : tariff B^i ≤ tax C B j 16 O x (tariff B)+tax C B j 16 O y (tariff B)) (ε : ℝ) :
    2*ε*(u x z-u x w) ≤
      ε^2*(tax C B j 16 O x (tariff B)+tax C B j 16 O y (tariff B)) +
      16*pathFactor B^2 * overlap G B j E x := by
  have b : 0 < B := by linarith [g.base]
  have m : 0 < scale B i := width_pos b (by decide) _
  have p := compare_ports C (u x) g a (show i+4 ≤ J by omega) (scale_fit g.base i)
    le_rfl (port_mono C py d (by omega : 1+scale B i ≤ 2*scale B i))
    (port_mono C px (G.self _).le (by omega : 0+scale B i ≤ 2*scale B i))
  have z₁ : 0 < tariff B := lt_of_lt_of_le zero_lt_one (tariff_one b)
  have y₁ := p.trans (mul_le_mul_of_nonneg_left (charge_bound
    (fun e e₁ r => k x e e₁ (r.trans (reach_mono b ij)))) (by positivity))
  refine (young_bound (pow_pos z₁ i) y₁ ε).trans
    (add_le_add (mul_le_mul_of_nonneg_left q (sq_nonneg _)) ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (one_box b h ij) (by positivity)

def compareCost (B : ℕ) := 16*pathFactor B^2 * capacityCost B

theorem extended (g : RangeOK B N J) (a : Ample B) (l : j+6 ≤ J)
    (v : covered C B J 16 j O) (h : ∀ e ∈ G.edges, 0 ≤ E e)
    (k : ∀ x, ∀ e ∈ G.edges, G.dist x e.x ≤ reach B j → e.cost O (u x) ≤ E e)
    (d : ∀ x, G.dist x (τ x) ≤ 1)
    (m : ∀ x z, G.dist (τ x) z ≤ scale B j + 16 → u x z = 1+u (τ x) z) (ε : ℝ) :
    ε*vol X ≤ ε^2*totalTax C B j 16 O (tariff B) +
      compareCost B * ∑ e ∈ G.edges, E e := by
  have b : 0 < B := by linarith [g.base]
  have t := tariff_one b
  choose i s p q using fun x => pick_port C g (by decide : 0 < 16) le_rfl
    (show j ≤ J by omega) v.1 (reach_room g l).1 (v.2 x)
  choose w z using p
  let T := fun x => tax C B j 16 O x (tariff B)
  have tp (x : X) : 0 ≤ T x := zero_le_one.trans (tax_one C (zero_le_one.trans t))
  have c (x : X) : G.dist x (w x) ≤ scale B j + 16 := by
    obtain ⟨_,_,f,_,g⟩ := z x
    exact C.triangle (f.trans (width_mono b 16 (s x))) g
  have P (x : X) (_ : x ∈ univ) :
      2*ε*((1+u (τ x) (w (τ x)))-u x (w x)) ≤ ε^2*(T x+T (τ x)) +
        16*pathFactor B^2 * overlap G B j E x := by
    let i₀ := max (i x) (i (τ x))
    have A (y) (e : i y ≤ i₀) : port C B J 16 (scale B i₀) O y (w y) :=
      port_mono C (z y) (G.self y).le (by rw [zero_add]; exact width_mono b 16 e)
    have D : tariff B^i₀ ≤ T x + T (τ x) := by
      rcases le_total (i x) (i (τ x)) with e|e
      · rw [show i₀ = i (τ x) from max_eq_right e]
        exact (q (τ x) _ t).trans (le_add_of_nonneg_left (tp _))
      rw [show i₀ = i x from max_eq_left e]
      exact (q x _ t).trans (le_add_of_nonneg_right (tp _))
    rw [← m x _ (c _)]
    exact edge_price C g a l h k (d x) (A _ (le_max_left ..)) (A _ (le_max_right ..))
      (max_le (s x) (s (τ x))) D ε
  have L := sum_le_sum P
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,Equiv.sum_comp τ (fun x => u x (w x)),
    add_sub_cancel_right,sum_const,nsmul_eq_mul,mul_one,card_univ,sum_add_distrib,
    ← mul_sum,← mul_sum,sum_add_distrib,Equiv.sum_comp τ T] at L
  have c₁ := mul_le_mul_of_nonneg_left (overlap_total C g.base h j)
    (by positivity : 0 ≤ 16*pathFactor B^2)
  change ε*(Fintype.card X:ℝ) ≤ ε^2 * (∑ x, T x) + _
  unfold compareCost
  linarith only [L,c₁]

end Conduct
end Gap

end PD3
