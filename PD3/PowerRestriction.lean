module

public import PD3.PowerFinite

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {ι : Type} [Fintype ι] {Ω : Type} [Fintype Ω]
  (c : Wiring S G) (ρ : ι → ℝ) (g : ι → S → S → ℝ)
  (μ : Law Ω) (P : Ω → Finset S) (p : Ω → G → Law Bool)
  (good : Ω → Finset S → (G → Bool) → Prop) (e : ℕ)

theorem restrict_law (H : Ω → Prop) :
    ∃ ν : Law Ω, ∀ F : Ω → ℝ, μ.E (fun o => ind (H o)*F o) = μ.prob H * ν.E F := by
  suffices z : ∃ ν : Law Ω, ∀ o, μ.mass o * ind (H o) = μ.prob H * ν.mass o by
    obtain ⟨ν,h⟩ := z
    refine ⟨ν,fun F => ?_⟩
    rw [Law.E,Law.E,mul_sum]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc,h,mul_assoc]
  have k (o) := mul_nonneg (μ.nonneg o) (ind_mem (H o)).1
  rcases (μ.prob_mem H).1.eq_or_lt with p|p
  · refine ⟨μ,fun o => ?_⟩
    rw [← p,zero_mul]
    exact le_antisymm ((single_le_sum (fun i _ => k i) (mem_univ o)).trans p.ge) (k o)
  refine ⟨⟨fun o => μ.mass o * ind (H o) / μ.prob H,
    fun o => div_nonneg (k o) p.le,?_⟩, fun o => (mul_div_cancel₀ _ p.ne').symm⟩
  rw [← sum_div]
  exact div_self p.ne'

theorem weighted_pins (H : Ω → Prop) (B : Finset S) (q : ∀ i, 0 ≤ ρ i)
    (a : ∀ i, Conserved c (g i)) :
    ∃ U ⊆ B,
      μ.E (fun o => ind (H o) * (joint (p o)).E fun w => total c (P o) ρ g w ^ (e+1)) ≤
      2*master e * μ.E (fun o => ind (H o) * (joint (p o)).E fun w =>
        diagonal c (P o ∪ B) ρ g w e) +
      μ.E (fun o => ind (H o) * (joint (p o)).E fun w =>
        demand c (P o ∪ U) ρ g w (p o) (good o U) e B.card ^ (e+1)) := by
  obtain ⟨ν,u⟩ := restrict_law μ H
  obtain ⟨U,k,r⟩ := exists_mem_eq_sup' (show B.powerset.Nonempty from ⟨B,mem_powerset.mpr subset_rfl⟩)
    (demandMean c ρ g ν P p good e B.card)
  have j := finite_moment c ρ g ν P p good e B q a (empty_subset _)
  unfold worst at j
  rw [r] at j
  simp only [totalMean,diagMean,demandMean,union_empty] at j
  refine ⟨U,mem_powerset.mp k,?_⟩
  rw [u,u,u]
  have h := mul_le_mul_of_nonneg_left j (μ.prob_mem H).1
  rw [mul_add,mul_left_comm (μ.prob H) (2*master e)] at h
  exact h

end Current.Moment

end PD3
