module

public import PD3.TagRates

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Harmonic (Vertex around moving)
namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}
open Wind CurrentBand
variable {h : ℕ} {β σ δ ε : ℝ} {ok : Both n t s m → Prop}

open Canopy

open Marks
variable {q e : ℕ}

variable {Q N r : ℕ} {τ γ : ℝ} {T : ℕ → Depth}
set_option synthInstance.maxSize 1024

theorem test_bound (μ : Law Ω) (g : Ω → ℝ) {a : ℝ}
    (y : ∀ f : Ω → ℝ, (∀ o, |f o| ≤ 1) → μ.E f = 0 →
      |μ.E (fun o => f o * g o)| ≤ a) (c : ℝ) :
    μ.E (fun o => |g o - c|) ≤ 2*a + |μ.E g-c| := by
  let u o := ind (c < g o)
  have b : μ.E u ∈ Set.Icc (0:ℝ) 1 := μ.prob_mem (fun o => c < g o)
  have t := abs_le.mp (y (fun o => u o - μ.E u) (fun o =>
    abs_le.mpr (by have v : u o ∈ Set.Icc (0:ℝ) 1 := ind_mem _
                   constructor <;> linarith [v.1,v.2,b.1,b.2]))
    (by rw [Law.sub,Law.const,sub_self]))
  have e (o) : |g o-c| =
      2*((u o - μ.E u)*g o)+(2*μ.E u-1)*(g o-c)+2*c*(μ.E u-u o) := by
    unfold u
    by_cases w : c < g o
    · rw [ind_true w,abs_of_pos (sub_pos.mpr w)]; ring
    rw [ind_false w,abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt w))]; ring
  simp only [e,Law.add,Law.const_mul,Law.sub,Law.const,sub_self,mul_zero,add_zero]
  have r : |2 * μ.E u-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [b.1,b.2])
  exact add_le_add (by gcongr;exact t.2) ((le_abs_self _).trans
    ((abs_mul ..).trans_le (mul_le_of_le_one_left (abs_nonneg _) r)))

def Concentrates (s : ℝ) (A : Setup) (q : ℕ) (K : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ e : ℕ, 0 < e → ∀ᶠ n in atTop, ∀ ρ, Region e q n ρ →
    ∀ᶠ m : ℕ in atTop,
    (lot n s ρ A.p m).E (fun o => |refDensity A 0 o - K|) ≤ ε

theorem ref_concentration {K : ℝ} (u : Matched s A β q) (v : TrialLimit s Q)
    (k : WidePin s K) : Concentrates s A (max q Q) K := by
  intro ε d e p
  have g : 0 < ε/8 := by positivity
  have w := (joint_rates u v).mean k
  filter_upwards [decorrelation u v _ g e p,w _ g e p,v _ g,
    u.1.2.2.2.2.2.1 e p,logSide_top.eventually (eventually_ge_atTop 1)] with n j b r y h
  intro ρ a
  filter_upwards [j ρ a,r ρ a.1 (weaker a h (le_max_right ..)).2.1,y ρ (weaker a h (le_max_left ..))]
    with m j₁ r₁ c
  obtain ⟨l,f⟩ := c
  refine (test_bound _ _ j₁ K).trans ?_
  have z := (abs_sub_le _ _ _).trans (add_le_add (r₁ A β l f) (b ρ a))
  have eq : (lot n s ρ A.p m).E (refDensity A 0) = referenceRate A ρ s n m := by
    unfold refDensity referenceRate
    simp only [div_eq_mul_inv,Law.mul_const]
  rw [eq]
  linarith only [z]

theorem concentrated :
    ∀ᶠ s in atTop, ∃ (A : Setup) (β K : ℝ) (q : ℕ), Finance s A β q ∧
      Physical s K ∧ UniformMean s K q ∧ Concentrates s A q K := by
  filter_upwards [matched,trial_limit,pin_mean_limit] with s z y x
  obtain ⟨A,β,q,u⟩ := z
  obtain ⟨Q,v⟩ := y
  obtain ⟨K,_,_,k,_,p,_⟩ := x
  exact ⟨A,β,K,max q Q,raise_finance u.1 (le_max_left ..),p,(joint_rates u v).mean k,
    ref_concentration u v k⟩
end Panel
end Gap.Sync

end PD3
