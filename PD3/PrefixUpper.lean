module

public import PD3.PrefixLog

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Gap.Wind

def logRank (r n : ℕ) : ℕ := ⌈logSide n ^ r⌉₊

def PrefixUpper (s v : ℝ) (m : ℕ) : Prop :=
  ∀ r : ℕ, ∀ b : ℝ, v < b → ∀ᶠ n : ℕ in atTop,
    (∫ ω, prefixEnergy s n (logRank r n) ω ^ m ∂law 3 s) < b

theorem moment_iff_prefix :
    ∀ᶠ s : ℝ in atTop, ∀ e : ℕ, ∀ v : ℝ,
      MomentUpper s v (e+1) ↔ PrefixUpper s v (e+1) := by
  filter_upwards [prefix_log,eventually_gt_atTop 0] with s g hs
  intro e v
  constructor
  · intro m r b hb
    filter_upwards [m b hb] with n hn
    exact lt_of_le_of_lt (sub_nonneg.mp (prefix_compare hs n (logRank r n) e).1) hn
  intro p b hb
  obtain ⟨r,u⟩ := g e 0
  have h := u (logRank r) (Eventually.of_forall fun n =>
    (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
  simp only [pow_zero,one_mul] at h
  obtain ⟨c,l,y⟩ := exists_between hb
  filter_upwards [p r c l,h.eventually (gt_mem_nhds (sub_pos.mpr y))] with n hn j
  linarith only [hn,j]

/-- A reduction with no need for pointwise control over the remaining
cycles. The bound must hold for *every* fixed logarithmic exponent. -/
theorem strong_iff_prefix :
    StrongTheorem ↔ ∀ᶠ s : ℝ in atTop,
      ∃ K : ℝ, Physical s K ∧ Joint s K ∧ PrefixUpper s (13*K^2/24) 2 := by
  rw [strong_iff]
  constructor
  · rintro ⟨s₀,_,h⟩
    filter_upwards [eventually_ge_atTop s₀,moment_iff_prefix] with s l b
    obtain ⟨K,p,j,m⟩ := h s l
    exact ⟨K,p,j,(b 1 _).mp m⟩
  intro h
  obtain ⟨s₀,l⟩ := eventually_atTop.1 ((h.and moment_iff_prefix).and (eventually_gt_atTop 0))
  refine ⟨s₀,(l _ le_rfl).2,fun s hs => ?_⟩
  obtain ⟨⟨⟨K,p,j,m⟩,b⟩,_⟩ := l _ hs
  exact ⟨K,p,j,(b 1 _).mpr m⟩

end PD3
