module

public import PD3.PricePoisson
public import PD3.BlendExpand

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

open CurrentBand Canopy Wind Marks
namespace Price
variable {q e h i : ℕ} {β ε δ : ℝ} {w : ℕ → ℝ}
set_option synthInstance.maxSize 1024

open Panel
variable {c : ℝ}

theorem Suitable.slant_charge (a : Suitable s A β q) :
    Valued s A β (fun _ _ l _ => slantIncome A l) := by
  have x (ι : Fin 3) : Valued s A β (fun _ _ l _ => Panel.income A l ι) := by
    obtain ⟨c,u⟩ := a.income
    refine ⟨c,fun w v => ?_⟩
    obtain ⟨Q,r⟩ := u w v
    refine ⟨Q,?_⟩
    filter_upwards [r] with n j ρ k
    filter_upwards [j ρ k] with m b l i f _
    exact b l i f ι
  exact (((x 0).add (x 1)).scale zero_le_two).change (fun _ _ _ v _ _ u => slant_cost v u)

theorem assessed_slant (v : Funded A β ρ l)
    (a : Assessed A l ρ (slantIncome A l) c ε)
    (e : missed A.B A.r n * (stormCost s A.p * V n^7) ≤ 1) :
    Approximated (lot n s ρ A.p m) (slantDensity A) c (1/V n + ε) := by
  obtain ⟨g,r,u,z,x,t,w⟩ := a
  let μ := lot n s ρ A.p m
  let f := referenceMean (table n s m) slant A.p
  have y := V_pos n
  have hn (o : draw n s m) : 0 ≤ f o := reference_nn o
  have j (o) : slantIncome A l o ≤ f o := by
    unfold slantIncome
    split
    · exact le_rfl
    exact hn o
  have b := slant_outside v e
  refine approx_of_bound (fun o => div_nonneg (hn o) y.le) u t
    (fun o => (f o - slantIncome A l o + r o)/V n)
    (fun o => div_nonneg (add_nonneg (sub_nonneg.mpr (j o)) (z o)) y.le) ?_ ?_
  · intro o
    have a : slantIncome A l o ≤ V n * g o + r o := by
      by_cases k : Pool.usable A l o
      · exact x o k
      rw [slantIncome,ite_eq_right k]
      exact add_nonneg (mul_nonneg y.le (u _)) (z _)
    change f o / V n ≤ _
    field_simp
    linarith only [a]
  simp only [div_eq_mul_inv,Law.mul_const,Law.add,Law.sub]
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_iff₀ y,add_mul,div_mul_cancel₀ _ y.ne']
  change μ.E f - μ.E (slantIncome A l) + μ.E r ≤ _
  linarith only [b,w]

def SlantApprox (s : ℝ) (A : Setup) :=
  ∃ c, ∀ w, Scale w → ∃ Q, ∀ᶠ n in atTop, ∀ ρ, Region 1 Q n ρ →
    ∀ᶠ m in atTop, Approximated (lot n s ρ A.p m) (slantDensity A) c (1/w n)

theorem Suitable.slant_bound (a : Suitable s A β q) : SlantApprox s A := by
  obtain ⟨c,e⟩ := a.slant_charge
  refine ⟨c,fun w u => ?_⟩
  have z := (scale_const (by norm_num : (1:ℝ) ≤ 2)).mul u
  obtain ⟨Q,h⟩ := e _ z
  refine ⟨max q Q,?_⟩
  filter_upwards [a.2.2.2.2,h,storm_small A.B A.r s A.p,u.2,z.1.lt_side,
    logSide_top.eventually (eventually_ge_atTop 1)] with n r t d p f j
  intro ρ y
  filter_upwards [r ρ (weaker y j (le_max_left ..)),t ρ (weaker y j (le_max_right ..))]
    with m b k
  obtain ⟨l,v,w₀⟩ := b
  have a₀ : 2*w n ≤ V n := by
    rw [vol_cube]
    exact ((le_abs_self _).trans f.le).trans
      (le_self_pow₀ (by linarith [sideR_ge n]) (by decide))
  have y₀ : 0 < w n := by linarith
  obtain ⟨g,u₀,u₁,u₂,u₃⟩ := assessed_slant w₀ (k _ v w₀ 0) d
  exact ⟨g,u₀,u₁,u₂,u₃.trans ((add_le_add (one_div_le_one_div_of_le
    (by positivity : 0 < 2*w n) a₀) le_rfl).trans_eq (by ring))⟩

variable {Q : ℕ} {K : ℝ}

def SlantMean (s K : ℝ) (A : Setup) (q : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ρ, Region 1 q n ρ →
    ∀ᶠ m in atTop, |(lot n s ρ A.p m).E (slantDensity A) - 2*K| ≤ ε

def SlantConc (s K : ℝ) (A : Setup) (q : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ρ, Region 1 q n ρ →
    ∀ᶠ m in atTop, (lot n s ρ A.p m).E (fun o => |slantDensity A o - 2*K|) ≤ ε

theorem slant_concentrates (u : DualControl s β A q) (v : SlantMean s K A Q) :
    SlantConc s K A (max q Q) := by
  intro ε d
  have g : 0 < ε/16 := by positivity
  filter_upwards [u _ g 1 zero_lt_one,v _ g,storm_small A.B A.r s A.p,
    V_limit.eventually (eventually_ge_atTop (1/(ε/16))),
    logSide_top.eventually (eventually_ge_atTop 1)] with n j h w r t
  intro ρ k
  filter_upwards [j ρ (weaker k t (le_max_left ..)),h ρ (weaker k t (le_max_right ..))] with m a b
  obtain ⟨l,z,y⟩ := a
  have i : 1/V n ≤ ε/16 := by
    rw [div_le_iff₀' (V_pos n)]
    exact (div_le_iff₀ g).mp r
  refine (test_bound _ _ (fun f t r => slant_product z w t (fun c i a => y c i a f t r))
    (2*K)).trans ?_
  linarith only [i,b,d]

end Price
end Gap.Sync

end PD3
