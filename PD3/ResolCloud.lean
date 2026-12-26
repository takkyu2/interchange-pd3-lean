module

public import PD3.ResolBlend
public import PD3.CloudDepth

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

section
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


open Current.Resol

open Spectrum Canopy Alarm Wind

variable {p ρ q s : ℝ} {i k : ℕ}

theorem enlarge_marks (X : Type) [DecidableEq X] [Fintype X]
    (u : 0 ≤ p) (v : p < 1) (b : p ≤ ρ) (e : ρ ≤ 1) :
    ∃ μ : Law (Finset X), μ.union (chooseSet X p) = chooseSet X ρ := by
  let t := (ρ-p)/(1-p)
  have z : 0 < 1-p := by linarith
  have f : 0 ≤ t := div_nonneg (sub_nonneg.mpr b) z.le
  have g : t ≤ 1 := (div_le_one z).mpr (by linarith)
  refine ⟨chooseSet X t,marks_union _ _ _ (fun x => ?_)⟩
  rw [Law.coin_false f g,Law.coin_false u v.le,Law.coin_false (u.trans b) e]
  unfold t
  field_simp
  ring

variable [Nonempty X] (C : Chart 3 N G)

theorem cloud_mean
    (g : RangeOK B N J) (a : Levels) (room : Room a J k)
    (u : 2 ≤ s) (hj : i ≤ J) (dt : a.δ = 1/s^104)
    (ed : ∀ z, D.C.edge z ∈ G.edges)
    (one : (D.C₀.deck D.p).OnePoint a (Sparse G B 2))
    (pc : priceFactor B * ((B^r:ℕ):ℝ)^3 * ((1/s)^90)^6 ≤ 1/2)
    (hot' : ∀ y, (joint D.p).prob (fun w => y ∈ hot G (B^r) q D.C l w) ≤
      ((1/s)^1000)^(6*2^(r+1)))
    (hi : capacity a i ≤ ρ * vol X) (hρ : ρ ≤ 1) :
    D.cloudFailure ρ C B J (B^r) (width B (B^r) i) q l ≤ depthCost B (B^r) N i 1 := by
  have v := vol_pos X
  have d := a.N_pos.trans_le (mult_bounds a i).2.2.1
  have f := capacity_half C g room hj
  obtain ⟨μ,hμ⟩ := enlarge_marks X (div_nonneg d.le v.le)
    ((div_lt_one v).mpr (by linarith)) ((div_le_iff₀ v).mpr hi) hρ
  unfold cloudFailure
  rw [← hμ,Law.union_E]
  refine (μ.mono (g := fun _ => depthCost B (B^r) N i 1) ?_).trans_eq (μ.const _)
  intro A
  have z := cloud_depth C D.C D.p l (D.A ∪ A) D.x g a room u hj dt ed one pc hot'
  rw [Law.prob,rateLaw,Law.pair_E] at z
  simp only [probe,union_assoc] at z
  exact z


end

open Spectrum Canopy Alarm Wind

/-- Numerical choices only. The pin density, size of the torus, and width
of the tent remain free. The length of the deterministic pin set is governed
by 2^k, separately from the bootstrap threshold u. -/
structure Scales where
  B : ℕ
  m : ℕ
  i : ℕ
  t : ℕ
  τ : ℕ
  u : ℕ
  k : ℕ
  H : ℕ
  jumps : ℕ
  M : ℕ
  s : ℝ
  δ : ℝ
  low : ℝ
  γ : ℝ
  ε : ℝ

namespace Scales
variable (S : Scales)
def R := S.B ^ S.m
def r := width S.B S.R S.i
def j := Wind.offset S.m S.i
def K := 32*S.s/S.low
def d : ℕ := 2^S.k
def span := 1+2*S.jumps*S.M
def O := 2*S.H+2+2*S.span
def Q := Layout.ceiling S.B S.j S.R S.r S.t S.K S.low

def ready (N J : ℕ) :=
  S.j ≤ J ∧ 16 ≤ S.R ∧ 0 < S.low ∧ S.low ≤ 1/2 ∧
  Moving.Top N S.t ∧ Tent.RangeEnd N S.τ ∧
  fitsCoarse N S.B S.j S.R S.r S.t S.τ S.u S.K S.low ∧ S.u ≤ S.d ∧
  S.d^2 ≤ N ∧ tight (rate S.d) S.ε S.H ∧ 2*S.r+1 ≤ S.H ∧ rate S.d < S.γ

def withinRange (N T : ℕ) := 16*T ≤ N ∧ T ≤ 2^S.t ∧ S.d ≤ T

def demand (V : ℝ) (N T : ℕ) (gap : ℝ) :=
  stageBill V N S.B S.j S.R S.r S.t S.τ S.u S.k T S.H S.O S.jumps S.K S.low
    S.s S.γ S.ε (irregular V S.s S.δ S.low) gap (depthCost S.B S.R N S.i 1)

end Scales


end Probe
end Gap

end PD3
