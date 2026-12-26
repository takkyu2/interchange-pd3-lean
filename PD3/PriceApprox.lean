module

public import PD3.PricePayoff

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

variable {Y : Type} [Fintype Y] {P : Law Y} {F G : Y → ℝ} {a b c : ℝ}

def Approximated (P : Law Y) (F : Y → ℝ) (c ε : ℝ) :=
  ∃ g : Y → ℝ, (∀ y, 0 ≤ g y) ∧ (∀ y, g y ≤ F y) ∧
    P.E (fun y => g y ^ 4) ≤ c ∧ P.E (fun y => |F y - g y|) ≤ ε

theorem approx_of_bound (h : ∀ x, 0 ≤ F x) (u : ∀ x, 0 ≤ G x) (v : P.E (fun x => G x ^ 4) ≤ c)
    (r : Y → ℝ) (p : ∀ x, 0 ≤ r x) (q : ∀ x, F x ≤ G x + r x) (j : P.E r ≤ ε) :
    Approximated P F c ε := by
  refine ⟨fun x => min (F x) (G x),fun _ => le_min (h _) (u _),fun _ => min_le_left ..,
    (P.mono fun _ => pow_le_pow_left₀ (le_min (h _) (u _)) (min_le_right ..) _).trans v,?_⟩
  refine le_trans (P.mono fun x => ?_) j
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left ..)),sub_le_comm]
  exact le_min (sub_le_self _ (p _)) (sub_le_iff_le_add'.mpr (by linarith [q x]))

open Panel

theorem assessed_ref (v : Funded A β ρ l) (α : Fin 3)
    (a : Assessed A l ρ (income A l α) c ε)
    (e : missed A.B A.r n * (stormCost s A.p * V n^7) ≤ 1) :
    Approximated (lot n s ρ A.p m) (refDensity A α) c (1/V n + ε) := by
  obtain ⟨g,r,u,z,x,t,w⟩ := a
  let μ := lot n s ρ A.p m
  let f := referenceMean (table n s m) (direction α) A.p
  have y := V_pos n
  have hn (o : draw n s m) : 0 ≤ f o := reference_nn o
  have j (o) : income A l α o ≤ f o := by
    unfold income
    split
    · exact le_rfl
    exact hn o
  obtain ⟨_,_,_,_,_,_,_,_,hp,hf,hq,_⟩ := v.1
  have i := storm_moment (ρ*V n) hq hp v.2.1 hf (f := direction α) (dir_bound α) v.2.2.1
  rw [vol_eq] at i
  have b : μ.E f ≤ μ.E (income A l α) + 1 := outside_cost μ
    (fun o => by unfold income; split; exact hn o; exact le_rfl)
    (fun o _ h => (show f o = income A l α o from (ite_eq_left h).symm).le)
    v.2.2.2.1 i e
  refine approx_of_bound (fun o => div_nonneg (hn o) y.le) u t
    (fun o => (f o - income A l α o + r o)/V n)
    (fun o => div_nonneg (add_nonneg (sub_nonneg.mpr (j o)) (z o)) y.le) ?_ ?_
  · intro o
    have a : income A l α o ≤ V n * g o + r o := by
      by_cases k : Pool.usable A l o
      · exact x o k
      rw [income,ite_eq_right k]
      exact add_nonneg (mul_nonneg y.le (u _)) (z _)
    change f o / V n ≤ _
    field_simp
    linarith only [a]
  simp only [div_eq_mul_inv,Law.mul_const,Law.add,Law.sub]
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_iff₀ y,add_mul,div_mul_cancel₀ _ y.ne']
  change μ.E f - μ.E (income A l α) + μ.E r ≤ _
  linarith only [b,w]

def BoundedApprox (s : ℝ) (A : Setup) :=
  ∃ c, ∀ w, Scale w → ∃ Q, ∀ᶠ n in atTop, ∀ ρ, Region 1 Q n ρ →
    ∀ᶠ m in atTop, ∀ α, Approximated (lot n s ρ A.p m) (refDensity A α) c (1/w n)

theorem Suitable.bound (a : Suitable s A β q) : BoundedApprox s A := by
  obtain ⟨c,e⟩ := a.income
  refine ⟨c,fun w u => ?_⟩
  have z := (scale_const (by norm_num : (1:ℝ) ≤ 2)).mul u
  obtain ⟨Q,h⟩ := e _ z
  refine ⟨max q Q,?_⟩
  filter_upwards [a.2.2.2.2,h,storm_small A.B A.r s A.p,u.2,z.1.lt_side,
    logSide_top.eventually (eventually_ge_atTop 1)] with n r t d p f j
  intro ρ y
  filter_upwards [r ρ (weaker y j (le_max_left ..)),t ρ (weaker y j (le_max_right ..))]
    with m b k α
  obtain ⟨l,v,w₀⟩ := b
  have a₀ : 2*w n ≤ V n := by
    rw [vol_cube]
    exact ((le_abs_self _).trans f.le).trans
      (le_self_pow₀ (by linarith [sideR_ge n]) (by decide))
  have y₀ : 0 < w n := by linarith
  obtain ⟨g,u₀,u₁,u₂,u₃⟩ := assessed_ref w₀ α (k _ v w₀ α) d
  exact ⟨g,u₀,u₁,u₂,u₃.trans ((add_le_add (one_div_le_one_div_of_le
    (by positivity : 0 < 2*w n) a₀) le_rfl).trans_eq (by ring))⟩

end Price
end Gap.Sync

end PD3
