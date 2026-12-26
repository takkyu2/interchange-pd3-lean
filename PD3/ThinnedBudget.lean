module

public import PD3.FiringMass

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Wind
open Current Canopy Alarm

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  (S : Schedule I X) (p : I → Law Bool) {q low K s δ : ℝ}

open Probe Probe.Layout Real
variable {f : I → ℝ} {d t τ : ℕ} {l m : List I} (D : Probe I X)

theorem count_under_flag {h w : I → Bool} (u : 0 < (joint (Flags.rates low h)).mass w) :
    Flags.count univ w ≤ Flags.count univ h := by
  apply card_le_card
  intro i p
  exact mem_filter.mpr ⟨mem_univ _,Flags.status u (mem_filter.mp p).2⟩

theorem under_flags
    (a : proper N B J j R r q) (b : D.Sectioned G N f)
    (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
    (line : D.PinSpan G N r d)
    (order : D.C.order = l ++ m) (edges : ∀ i, D.C.edge i ∈ G.edges)
    (pk : 0 ≤ K) (p₀ : 0 < low) (p₁ : low ≤ 1/2)
    (e : absorbs N d τ (wholePrice N B j R r t τ K low) (bandPrice B j R r t τ K low))
    (h : I → Bool) :
    (joint (Flags.rates low h)).E (D.power f) ≤
      volumeFactor r d τ K (wholePrice N B j R r t τ K low) (bandPrice B j R r t τ K low) * vol X +
      errorFactor (vol X) τ K low (wholePrice N B j R r t τ K low) *
        (joint (Flags.rates low h)).prob (fun w => ¬ D.openCloud C B J R r q l w) +
      12 * (ind (¬Flags.Complete D.C G l K h) * (Flags.count univ h:ℝ)^2) := by
  let μ := joint (Flags.rates low h)
  by_cases ok : Flags.Complete D.C G l K h
  · obtain ⟨w,hw⟩ := positive_setting (Flags.rates low h)
    let Z := {D with p := Flags.rates low h, w := w}
    have v : Z.Window G l h K low := ⟨hw,rfl,p₀,p₁,pk,ok,⟨m,order⟩,edges⟩
    rw [ind_false (not_not.mpr ok),zero_mul,mul_zero,add_zero]
    exact v.current_bound C a b top endp line e
  rw [ind_true ok,one_mul]
  have vn : 0 ≤ vol X := by unfold vol; positivity
  have y := prices_nonneg N B j R r t τ K low
  have z := factors_nonneg (vol X) r d τ vn y.1 y.2 pk p₀
  refine le_add_of_nonneg_of_le (add_nonneg (mul_nonneg z.1 vn)
    (mul_nonneg z.2 (μ.prob_mem _).1)) (le_trans ?_ (le_of_eq (μ.const _)))
  apply μ.mono_on
  intro w hw
  exact (power_count D b.1 w).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (count_under_flag hw)) _) (by norm_num))

end Wind
end Gap

end PD3
