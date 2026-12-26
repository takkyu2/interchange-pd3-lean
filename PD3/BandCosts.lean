module

public import PD3.BandTune

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

open Probe Current.Resol Real
variable {a x y z v ε γ K : ℝ} {i j h : ℤ} {A H O r : ℕ}

open Canopy Wind
variable {B k J : ℕ} {δ u : ℝ}

open Probe.Layout
variable {ρ : ℝ}

def primary (B m : ℕ) (s : ℝ) (n : ℕ) :=
  bulkPrice (side n) B (Wind.offset m (testLevel n)) (B^m) (spanRadius B m n)
    (fineLevel n) (lastLevel n) (spanLength B m s n) (32*s/thinning n) (thinning n)

def invalid (s δ : ℝ) (n : ℕ) := irregular (V n) s δ (thinning n)

def ceilingPrice (B m : ℕ) (s : ℝ) (n : ℕ) :=
  Layout.ceiling B (Wind.offset m (testLevel n)) (B^m) (spanRadius B m n)
    (fineLevel n) (32*s/thinning n) (thinning n)

def hazard (B m : ℕ) (s : ℝ) (n : ℕ) :=
  bulkRisk (V n) (side n) B (Wind.offset m (testLevel n)) (B^m) (spanRadius B m n)
    (fineLevel n) (lastLevel n) (32*s/thinning n) (thinning n)

def risk (B m : ℕ) (s δ : ℝ) (n : ℕ) :=
  hazard B m s n * depthCost B (B^m) (side n) (testLevel n) 1 +
    V n * defect (V n) (32*s/thinning n) (ceilingPrice B m s n) (invalid s δ n)

def short (s δ : ℝ) (n A T r : ℕ) (gap : ℝ) :=
  6 * briefPrice (V n) (32*s/thinning n) (Probe.rate A) (exp (tests n)) (exp (-tests n))
    T r (A^3) (horizon A)
    (rateVolume (T+A^3) * leakPrice s A (A^3) (invalid s δ n) gap)

theorem demand_split (B m n k T : ℕ) (s δ x : ℝ) :
    (plan B m s δ n k).demand (V n) (side n) T x =
    primary B m s n * V n / (base k:ℝ) +
      V n * short s δ n (base k) T (spanRadius B m n) x + risk B m s δ n := by
  have eq : (base k:ℝ) = 2^k := by simp [base]
  rw [eq]
  unfold short risk
  rw [← add_assoc,mul_left_comm (V n) (6:ℝ)]
  rfl

theorem charge (p : a^400 ≤ T) (z : 16*T ≤ side n)
    (b : (base k:ℝ) = a) (g : 1000 ≤ a) (l : 2*tests n ≤ a) (v : 128*s + 2*tests n ≤ a)
    (f : Size a (32*s/thinning n) 1) (r : (spanRadius B m n:ℝ) ≤ a)
    (h : Size a (exp (-tests n)) (-100)) (j : Size a (exp (-tests n)*(V n)^2) (-100))
    (y : Size a (invalid s δ n) (-100)) (d : Size a x (-74))
    (w : Size a (risk B m s δ n) (-100)) :
    (plan B m s δ n k).demand (V n) (side n) T x ≤ (primary B m s n + 2) * V n / a := by
  have i : (T:ℝ)^3 ≤ V n := by
    rw [vol_cube]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) _
  have e : Size a (log (exp (tests n))) 1 := by
    rw [log_exp]
    exact Size.small h.1 (tests_pos _).le (by linarith only [l,tests_pos n])
  have u := h.smaller (exp_pos (64*s-a/2)).le (exp_le_exp.mpr (by linarith only [v]))
  have m₁ : short s δ n (base k) T (spanRadius B m n) x ≤ 1/a :=
    brief_bound g b p f i j e (exp_neg _).symm r y d u
  have one : 1 ≤ V n := by rw [vol_cube]; exact one_le_pow₀ (by linarith [sideR_ge n])
  have t := (w.up (j := -1) (by decide)).le
  rw [zpow_neg_one] at t
  have q : risk B m s δ n ≤ V n * (1/a) := by
    rw [one_div]
    exact t.trans (le_mul_of_one_le_left (inv_nonneg.mpr (zero_le_one.trans h.base)) one)
  rw [demand_split,b]
  calc
    _ ≤ primary B m s n * V n / a + V n * (1/a) + V n * (1/a) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left m₁ (V_pos n).le)) q
    _ = _ := by ring


variable {J i : ℕ}

theorem scale_estimate (b : 3 ≤ n)
    (g : RangeOK B (side n) J) (P : Profile B) (room : Room P.a J i)
    (dt : P.a.δ = 1/u^104) (cost : Costs B P.n u s δ) (hs : 8*P.s.u ≤ s)
    (tune : tuned B P.n (testLevel n) (side n) J (spanLength B P.n s n)
      (fineLevel n) (lastLevel n) s (thinning n))
    (e : (base k:ℝ) = a) (t : a^400 ≤ T) (z : 16*T ≤ side n)
    (hp : a^400 ≤ ρ*V n) (pr : ρ ∈ Set.Icc 0 1)
    (W : Finset (Point 3 n)) (line : Gap.diagonal (world n) (base k) ⊆ W)
    (h : 1000 ≤ a) (l : 2*tests n ≤ a) (v : 128*s + 2*tests n ≤ a)
    (c : (spanLength B P.n s n:ℝ) ≤ a) (cp : capacity P.a (testLevel n) ≤ a)
    (f : Size a (32*s/thinning n) 1)
    (an : Size a (anchorLoss B (Wind.offset P.n (testLevel n)) (B^P.n)
      (spanRadius B P.n n) (fineLevel n) (32*s/thinning n) (thinning n)) 1)
    (exp₀ : Size a (exp (-tests n)) (-100))
    (exp₂ : Size a (exp (-tests n)*(V n)^2) (-100))
    (depth : Size a (depthCost B (B^P.n) (side n) (testLevel n) ((u^104)^2)) (-100))
    (y : Size a (invalid s δ n) (-100)) (w : Size a (risk B P.n s δ n) (-100)) :
    average d W s ρ T ≤ (primary B P.n s n + 2) * V n / a := by

  obtain ⟨ready,within⟩ := plan_ready (δ := δ) tune e h t z l c
  have r : (spanRadius B P.n n:ℝ) ≤ a :=
    (Nat.cast_le.mpr tune.2.2.1).trans c
  have j : a^400 ≤ V n := hp.trans (mul_le_of_le_one_left (V_pos n).le pr.2)
  obtain ⟨cut,mul₁,mul₂⟩ := topCut_bounds h e j cp
  have cap := cp.trans ((le_self_pow₀ f.base (show 400 ≠ 0 by decide)).trans hp)
  refine (physical_bound d _ b g P room rfl dt cost hs ready within cap pr cut W line).trans ?_
  obtain ⟨_,_,_,dr,dn⟩ := space_limits h e t z r
  obtain ⟨level,sz,_,_,pos,small,tp,_⟩ := tune
  have ret := return_bound g P room dt cost hs tp level sz pos small dr dn mul₁ mul₂ cut
  have res := mass_estimate h e cut (miss_small h hp pr.1) an depth y exp₀
    (by linarith only [l,tests_pos n]) ret
  exact charge t z e h l v f r exp₀ exp₂ y res w


end CurrentBand
end Gap

end PD3
