module

public import PD3.PowerTuple

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {ι : Type} [Fintype ι] (c : Wiring S G) (P : Finset S)
  (ρ : ι → ℝ) (g : ι → S → S → ℝ) (w : G → Bool)
variable (p : G → Law Bool) (good : (G → Bool) → Prop) (e : ℕ)

def other (A : Finset S) := ∑ x ∈ P \ A, arcSize c P ρ g w x

def conditional (A : Finset S) := (joint p).cond (reveal c P A) w
  (fun v => other c P ρ g v A)

def screenCost (A : Finset S) := ∑ i, ρ i * screenEnergy c p P A (g i) w

def product {e : ℕ} (v : Fin e → S) := ∏ i, arcSize c P ρ g w (v i)

def arcInteraction := ∑ x ∈ P, (arcs c P ρ g w - arcSize c P ρ g w x)^e * arcSize c P ρ g w x

theorem hold_product {e : ℕ} {v : Fin e → S} (k : v ∈ tuples P e) (u : G → Bool)
    (h : reveal c P (starts v) w = reveal c P (starts v) u) :
    product c P ρ g w v = product c P ρ g u v := by
  refine prod_congr rfl fun a _ => congrArg (quad ρ) ?_
  exact funext fun i => reveal_flow (starts_sub P k) h (g i) (mem_image_of_mem _ (mem_univ a))

theorem conditional_sum (A : Finset S) :
    conditional c P ρ g w p A = ∑ i, ρ i * screenMean c p P A (g i) w := by
  have k (u) : other c P ρ g u A = ∑ i, ρ i * otherArcs (c.perm u) P A (g i) := by
    simp only [other,arcSize,quad,otherArcs,mul_sum]
    rw [sum_comm]
    rfl
  simp only [conditional,k,screenMean,← Law.cond_mul]
  simp only [Law.cond,div_eq_mul_inv,mul_sum,Law.sum,sum_mul]

theorem conditional_le {A : Finset S} (k : A ⊆ P) (b : 0 < (joint p).mass w)
    (q : ∀ i, 0 ≤ ρ i) (a : ∀ i, Conserved c (g i)) :
    conditional c P ρ g w p A ≤ screenCost c P ρ g w p A := by
  rw [conditional_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (screen_bound k b (a i)) (q i)

theorem conditional_actual {M : ℝ} (A : Finset S) (b : 0 < (joint p).mass w)
    (q : ∀ i, 0 ≤ ρ i) (a : ∀ v, 0 < (joint p).mass v → arcs c P ρ g v ≤ M) :
    conditional c P ρ g w p A ≤ M :=
  cond_upper _ _ _ b _ fun v h => le_trans
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => qpos q _)) (a v h)

end Current.Moment

end PD3
