module

public import PD3.PinLimit
public import PD3.AbelPhysical

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin

variable {s K : ℝ} {t : ℕ → ℕ}

/-- First send volume to infinity with fixed pin density 1/m and a growing
lower cycle cutoff. The kernel is the exact unrestricted-time geometric
average on infinite lattice cycles, with no diagonal limit here. -/
theorem inner_limit (hs : 0 < s) (ht : subSide t) (hd : Tendsto t atTop atTop)
    {m : ℕ} (hm : 1 < m) :
    Tendsto (fun n => mean s (1/m) n (t n)) atTop
      (𝓝 (Abel.geometric (rawSecond s) m)) := by
  have a : (1:ℝ) < m := by exact_mod_cast hm
  have h : 1/(m:ℝ) ∈ Set.Ioo 0 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr a⟩
  have e : geometric s (1/m) = ∑' j, rawSecond s (j+1) * Abel.mesh m ^ j :=
    tsum_congr fun j => mul_comm _ _
  have b := mean_limit hs h ht hd
  rw [e] at b
  exact b

def iterated (s K : ℝ) (t : ℕ → ℕ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ m : ℕ, 1 < m →
    Tendsto (fun n => mean s (1/m) n (t n)) atTop (𝓝 (a m))) ∧
    Tendsto a atTop (𝓝 K)

theorem physical_iff (hs : 0 < s) (ht : subSide t) (hd : Tendsto t atTop atTop) :
    Physical s K ↔ 0 < K ∧ iterated s K t := by
  rw [physical_iff_geometric hs]
  apply and_congr_right
  intro _
  constructor
  · exact fun a => ⟨_,fun _ hm => inner_limit hs ht hd hm,a⟩
  rintro ⟨a,h,t'⟩
  exact t'.congr' ((eventually_gt_atTop 1).mono fun m hm =>
    tendsto_nhds_unique (h m hm) (inner_limit hs ht hd hm))

theorem strong_iff_pins :
    StrongTheorem ↔ ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, 0 < K ∧ iterated s K Nat.sqrt ∧
        Joint s K ∧ MomentUpper s (13*K^2/24) 2 := by
  rw [strong_iff]
  refine exists_congr fun s₀ => and_congr_right fun hs₀ =>
    forall_congr' fun s => forall_congr' fun hs => exists_congr fun K => ?_
  rw [physical_iff (hs₀.trans_le hs) sqrt_cut sqrt_diverges,and_assoc]

end Pin

end PD3
