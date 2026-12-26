module

public import PD3.ResolSwap

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3



open Toth34 Toth34.Readers Toth34.Route
namespace Current
namespace Resol
open Damped
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {P A : Finset S} {x y z : S} {r t a b : ℝ}

variable {Ω : Type} [Fintype Ω] (μ : Law Ω) {M δ : ℝ}

variable {X : Type}

def rangeCost (s l M δ B : ℝ) := s*l*(2*M^2) + 2*M*(δ*s^2 + 2*s*(2*M*B))

theorem rangeCost_nonneg {s l B : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l) (h : 0 ≤ M)
    (hd : 0 ≤ δ) (hb : 0 ≤ B) :
    0 ≤ rangeCost s l M δ B := by unfold rangeCost; positivity

theorem rangeCost_mono {s l B s' l' B' M' δ' : ℝ}
    (hs : 0 ≤ s) (hl : 0 ≤ l) (h : 0 ≤ M) (hd : 0 ≤ δ) (hb : 0 ≤ B)
    (s₁ : s ≤ s') (l₁ : l ≤ l') (m₁ : M ≤ M') (d₁ : δ ≤ δ') (b₁ : B ≤ B') :
    rangeCost s l M δ B ≤ rangeCost s' l' M' δ' B' := by
  unfold rangeCost
  have := h.trans m₁
  have := hs.trans s₁
  have := hl.trans l₁
  have := hd.trans d₁
  have := hb.trans b₁
  gcongr

theorem spread_swaps (T : Finset X) (F : X → Ω → ℝ) (A : X → Ω → Prop) (N : X → Finset X)
    {L : ℝ} (j : ∀ x, ((N x).card : ℝ) ≤ L) (n : 0 ≤ M) (d : 0 ≤ δ)
    (a : ∀ x, ∀ w, |F x w| ≤ M)
    (s : ∀ x y, y ∉ N x →
      ∃ mix : Ω → Ω → Ω, Preserves μ mix ∧
        (∀ u v, ¬A x (mix u v) → ¬A x u → |F x (mix u v) - F x u| ≤ δ) ∧
         ∀ u v, ¬A y (mix u v) → ¬A y v → |F y (mix u v) - F y v| ≤ δ) :
    spread μ (fun w => ∑ x ∈ T, F x w) ≤
      rangeCost T.card L M δ (∑ x ∈ T, μ.prob (A x)) := by
  let D := fun x w => 2*M*ind (A x w)
  have b (x) : 0 ≤ μ.E (D x) :=
    μ.nonneg_E fun _ => mul_nonneg (by positivity) (ind_mem _).1
  have e (x y) (q : y ∉ N x) :
      cov μ (F x) (F y) ≤ 2*M*(δ + μ.E (D x) + μ.E (D y)) := by
    obtain ⟨mix,k,u,v⟩ := s x y q
    exact cov_swap μ _ _ _ _ (a x) (a y) k (fun i j =>
      oscillation (a x) d (u i j)) (fun i j => oscillation (a y) d (v i j))
  refine (spread_screen μ T F D N j n d a b e).trans_eq ?_
  simp only [D,Law.const_mul,← mul_sum,rangeCost,Law.prob]

end Resol
end Current

end PD3
