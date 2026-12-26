module

public import PD3.PortTail
public import PD3.FlagStatic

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

variable {ψ : X → X}

def placed (B J j : ℕ) (O : Finset X) (ψ : X → X) :=
  ∀ x, ∃ i ≤ j, port C B J 16 (scale B i) O x (ψ x) ∧
    tariff B ^ i ≤ tax C B j 16 O x (tariff B)

theorem place (g : RangeOK B N J) (l : j+6 ≤ J) (v : covered C B J 16 j O) :
    ∃ ψ, placed C B J j O ψ := by
  have b : 0 < B := by linarith [g.base]
  choose i s p q using fun x => pick_port C g (by decide : 0 < 16) le_rfl
    (show j ≤ J by omega) v.1 (reach_room g l).1 (v.2 x)
  choose ψ h using p
  exact ⟨ψ,fun x => ⟨i x,s x,h x,q x _ (tariff_one b)⟩⟩

theorem optimize {x a b : ℝ} (p : 0 < a) (g : ∀ ε : ℝ, 2*ε*x ≤ ε^2*a+b) :
    x^2 ≤ a*b := by
  have h := g (x/a)
  field_simp at h
  linarith

theorem placed_price (g : RangeOK B N J) (a : Ample B) (l : j+6 ≤ J)
    (v : placed C B J j O ψ) (f : X → ℝ) (d : G.dist x y ≤ 1) :
    (f (ψ y)-f (ψ x))^2 ≤
      (tax C B j 16 O x (tariff B)+tax C B j 16 O y (tariff B)) *
        (16*pathFactor B^2 * overlap G B j (fun e => e.cost O f) x) := by
  have b : 0 < B := by linarith [g.base]
  have t := tariff_one b
  obtain ⟨i,u,p,q⟩ := v x
  obtain ⟨m,u',p',q'⟩ := v y
  have tp (z : X) : 1 ≤ tax C B j 16 O z (tariff B) := tax_one C (zero_le_one.trans t)
  have x₀ : port C B J 16 (scale B (max i m)) O x (ψ x) := port_mono C p (G.self x).le (by rw [zero_add]; exact width_mono b 16 (le_max_left i m))
  have y₀ : port C B J 16 (scale B (max i m)) O y (ψ y) := port_mono C p' (G.self y).le (by rw [zero_add]; exact width_mono b 16 (le_max_right i m))
  have k : tariff B^(max i m) ≤ tax C B j 16 O x (tariff B)+tax C B j 16 O y (tariff B) := by
    rcases max_choice i m with h|h <;> rw [h] <;> linarith only [tp x,tp y,q,q']
  apply optimize (by linarith only [tp x,tp y])
  exact edge_price C g a l (u := fun _ => f) (E := fun e => e.cost O f)
    (fun e _ => e.cost_nonneg ..) (fun _ _ _ _ => le_rfl) d x₀ y₀ (max_le u u') k


def account (G : Ground X) (B j : ℕ) (O : Finset X) (f : X → ℝ) (e : Bond X) :=
  16*pathFactor B^2 * overlap G B j (fun z => z.cost O f) e.x

omit [Fintype X] in
theorem balance (b : 0 < B) (G : Ground X) (j : ℕ) (O : Finset X) (f : X → ℝ) (x : X) :
    0 ≤ overlap G B j (fun z => z.cost O f) x := by
  have p := zero_le_one.trans (tariff_one b)
  exact sum_nonneg fun _ _ => mul_nonneg (by positivity)
    (box_nn fun e _ => e.cost_nonneg ..)

omit [Fintype X] in
theorem account_nn (b : 0 < B) (G : Ground X) (j : ℕ) (O : Finset X) (f : X → ℝ) (e : Bond X) :
    0 ≤ account G B j O f e := mul_nonneg (by positivity) (balance b ..)

include C in
theorem total_account (b : 100000 ≤ B) (j : ℕ) (O : Finset X) (f : X → ℝ) :
    (∑ e ∈ G.edges, account G B j O f e) ≤ 16*compareCost B * G.energy O f := by
  let F := overlap G B j (fun z => z.cost O f)
  have t : ∀ x, 0 ≤ F x := balance (by omega : 0 < B) G j O f
  have m : (∑ e ∈ G.edges, F e.x) ≤ 8*∑ x, F x :=
    (sum_le_sum (fun e _ => le_add_of_nonneg_right (t e.y))).trans (Probe.sum_ends G F t)
  have p := overlap_total C b (E := fun e => e.cost O f) (fun e _ => e.cost_nonneg ..) j
  unfold account
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (m.trans (mul_le_mul_of_nonneg_left p (by norm_num)))
    (by positivity : 0 ≤ 16*pathFactor B^2)).trans_eq ?_
  unfold compareCost Ground.energy
  ring

theorem port_gradient (g : RangeOK B N J) (a : Ample B) (l : j+6 ≤ J)
    (v : placed C B J j O ψ) (c : 2*tariff B ≤ 2^k) (f : X → ℝ) :
    Tent.weightedEnergy G (f ∘ ψ)
      (fun x => rare C B j 16 O x (tariff B)) (account G B j O f) (2*(1+64^k)) k := by
  intro i e u
  have b : 0 < B := by linarith [g.base]
  have d : G.dist e.x e.y ≤ 1 := by simpa [G.self] using (G.step e.x e u).2
  simp only [Bond.cost,notMem_empty,not_false_eq_true,and_self,↓reduceIte,comp_apply]
  rw [sub_sq_comm]
  apply (placed_price C g a l v f d).trans
  apply mul_le_mul_of_nonneg_right _ (account_nn b ..)
  have t := tax_split C (B := B) (J := j) (R := 16) (O := O) (zero_le_one.trans (tariff_one b)) c i
  rw [add_div]
  linarith only [t e.x,t e.y]



def testPrice (B j k h L : ℕ) (O : Finset X) (F : X → ℝ) :=
  11000000000*Tent.tailPrice G F (fun x => rare C B j 16 O x (tariff B))
    (2*(1+64^k)) k h L * (16*compareCost B)

theorem test_price_nn (B j k h L : ℕ) (O : Finset X) (F : X → ℝ) :
    0 ≤ testPrice C B j k h L O F := by
  unfold testPrice Tent.tailPrice compareCost capacityCost
  have z := Tent.high_nonneg F (fun x => rare C B j 16 O x (tariff B))
  have v : 0 ≤ ∑ i ∈ Ico h (L+1), (i+1:ℝ)^(k+2) * Tent.band G F (2^i) :=
    sum_nonneg fun i _ => mul_nonneg (by positivity) (Tent.band_nonneg ..)
  positivity

theorem port_tail {h t : ℕ} (g : RangeOK B N J) (a : Ample B) (l : j+6 ≤ J)
    (v : placed C B J j O ψ) (c : 2*tariff B ≤ 2^k) (f F : X → ℝ) (o : X)
    (w : Tent.RangeEnd N L) (m : Moving.Top N t) (z : h ≤ L) :
    ((∑ x, F x*f (ψ x)) - (∑ x, F x)*Moving.level C (f ∘ ψ) t o -
      Tent.truncated G F (f ∘ ψ) (2^h))^2 ≤ testPrice C B j k h L O F * G.energy O f := by
  have b : 0 < B := by linarith [g.base]
  have y := Tent.truncate_price C (port_gradient C g a l v c f)
    (fun _ _ => account_nn b ..) (by positivity) w F o m z
  unfold testPrice
  rw [mul_assoc _ (16*compareCost B)]
  apply y.trans
  apply mul_le_mul_of_nonneg_left (total_account C g.base j O f)
  unfold Tent.tailPrice
  have u := Tent.high_nonneg F (fun x => rare C B j 16 O x (tariff B))
  have v' : 0 ≤ ∑ i ∈ Ico h (L+1), (i+1:ℝ)^(k+2) * Tent.band G F (2^i) :=
    sum_nonneg fun i _ => mul_nonneg (by positivity) (Tent.band_nonneg ..)
  positivity


end Conduct
end Gap

end PD3
