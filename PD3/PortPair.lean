module

public import PD3.PortScene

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

def residue (F f : Point 3 n → ℝ) (i : ℕ) :=
  (∑ x, F x * f x) - (∑ x, F x) * Moving.level (world n) f (fineLevel n) (origin n) -
    Tent.truncated (tor n) F f (2^i)

theorem port_test (g : RangeOK B (side n) (Gap.level B n))
    (a : testLevel n+6 ≤ Gap.level B n)
    (amp : Ample B) (v : 2*tariff B ≤ 2^k)
    (end₀ : Tent.RangeEnd (side n) (lastLevel n))
    (p : ℝ) (L : List (Indices 3 n s m)) (o : draw n s m) (e : light B p L o) :
    ∃ ψ, placed (world n) B (Gap.level B n) (testLevel n) (obstacles p L o) ψ ∧
      ∀ d : Fin 3, ∀ f : Point 3 n → ℝ, ∀ i ≤ lastLevel n,
        residue (sceneFlow d o) (f ∘ ψ) i ^ 2 ≤ scenePrice B k i d (obstacles p L) o *
          (tor n).energy (obstacles p L o) f := by
  obtain ⟨ψ,w⟩ := place (world n) g a e
  exact ⟨ψ,w,fun d f _ l => port_tail (world n) g amp a w v f (sceneFlow d o)
    (origin n) end₀ (top_fine n) l⟩

/-- Spatial pairing estimate for the original gated model. A single port map
works for every potential, even when chosen after seeing all the gates. -/
theorem spatial_pairing :
    ∀ᶠ s : ℝ in atTop, ∃ (B k q : ℕ) (p D : ℝ), Ample B ∧ 0 < p ∧ p ≤ 1/2 ∧ 0 < D ∧
      Rapid (loss B) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop,
        ∀ r : ℕ, 0 < r → ∀ᶠ n in atTop, ∀ ρ : ℝ,
          logSide n^q ≤ ρ*V n → ρ ∈ Set.Icc 0 1 → ρ^r * sideR n ≤ 1 →
          ∀ᶠ m in atTop, 0 ≤ chance s m ∧ chance s m ≤ p ∧
          ∃ L : List (Indices 3 n s m), (∃ l, (table n s m).order = L ++ l) ∧
            (lot n s ρ p m).prob (fun o => ¬light B p L o) ≤ loss B n ∧
            (∀ d : Fin 3, (lot n s ρ p m).E (scenePrice B k 0 d (obstacles p L)) ≤ D*V n ∧
              (lot n s ρ p m).E (scenePrice B k h d (obstacles p L)) ≤ ε*V n) ∧
            ∀ o : draw n s m, light B p L o →
              ∃ ψ, placed (world n) B (Gap.level B n) (testLevel n) (obstacles p L o) ψ ∧
              ∀ d : Fin 3, ∀ f : Point 3 n → ℝ, ∀ i ≤ lastLevel n,
                residue (sceneFlow d o) (f ∘ ψ) i ^ 2 ≤ scenePrice B k i d (obstacles p L) o *
                  (tor n).energy (obstacles p L o) f := by

  filter_upwards [scenes,bill_total,bill_tail] with s a b f
  obtain ⟨B,u,p,amp,hp,c,l⟩ := a
  obtain ⟨k,v⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (2*tariff B))).exists
  change 2*tariff B ≤ 2^k at v
  obtain ⟨q,y⟩ := b k
  obtain ⟨D,dp,y'⟩ := y B
  obtain ⟨w,x⟩ := f k
  refine ⟨B,k,u+q+w,p,D,amp,hp,c,dp,loss_rapid B,?_⟩
  intro ε e
  filter_upwards [x B ε e] with h z
  intro r hr
  filter_upwards [l,y' r hr,z r hr,last_end,last_top.eventually (eventually_ge_atTop h),
    logSide_top.eventually (eventually_ge_atTop 1)] with n g t j en _ o
  intro ρ i pr d
  have a₁ := (pow_le_pow_right₀ o (show u ≤ u+q+w by omega)).trans i
  have t₁ := t ρ ((pow_le_pow_right₀ o (show q ≤ u+q+w by omega)).trans i) pr d
  have j₁ := j ρ ((pow_le_pow_right₀ o (show w ≤ u+q+w by omega)).trans i) pr d
  filter_upwards [g.2.2,t₁,j₁] with m e₁ e₂ e₃
  obtain ⟨b₁,b₂,L,k₁,k₂⟩ := e₁
  obtain ⟨a₂,a₃⟩ := k₂ ρ a₁ pr.2
  exact ⟨b₁,b₂,L,k₁,a₂,fun d => ⟨(a₃ k 0 d).trans (e₂ d),(a₃ k h d).trans (e₃ d)⟩,
    port_test g.1 g.2.1 amp v en p L⟩

end Conduct
end Gap

end PD3
