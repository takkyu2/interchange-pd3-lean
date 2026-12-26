module

public import PD3.PriceTrigger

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

variable {Y : Type} [Fintype Y] {X : Type} [DecidableEq X] [Fintype X]
  {G : Ground X} {N j J : ℕ} (C : Chart 3 N G) (μ : Law Y) (O : Y → Finset X)

theorem rare_four (b : 0 < B) (w : priceFactor B * (16:ℝ)^3 * (2*p)^6 ≤ 1/2)
    (v : ∀ U, Sparse G B 2 U → U.card ≤ 6*2^J →
      μ.prob (fun o => U ⊆ O o) ≤ p^U.card) (a : ℝ) (x : X) :
    μ.E (fun o => (rare C B J 16 (O o) x a ^ 2)^4) ≤ allowance (premium a) := by
  have r : 0 ≤ premium a := by unfold premium; positivity
  simp only [rare_sq]
  refine (μ.mono fun o => range_four
    (fun i => rareAt a i * ind (trigger C B 16 i (O o) x)) (J+1)).trans ?_
  simp only [mul_pow,four_ind,Law.sum,Law.const_mul]
  refine le_trans ?_ (((allowance_sum r).sum_le_tsum (range (J+1))
    (fun i _ => by positivity)).trans (le_add_of_nonneg_left zero_le_one))
  apply sum_le_sum
  intro i hi
  refine le_trans ?_ (rare_unit a i)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (strong_trigger C μ O b (Nat.le_of_lt_succ (mem_range.mp hi)) w v x)
    (by positivity)) (by positivity)

def Rich (B : ℕ) (p ρ : ℝ) (l : List (Indices 3 n s m)) :=
  ∀ x, (lot n s ρ p m).E (fun o =>
    (rare (world n) B (testLevel n) 16 (Conduct.obstacles p l o) x (tariff B) ^ 2)^4) ≤
      allowance (premium (tariff B))

theorem rich {j : ℕ} {t δ : ℝ} (u : 1 ≤ s) (b : 0 < B) (c : Costs B j t s δ)
    (v : ∀ U, Sparse (tor n) B 2 U → U.card ≤ 6*2^testLevel n →
      (lot n s ρ p m).prob (fun o => U ⊆ fog j B p l o) ≤ ((1/t)^90)^U.card) :
    Rich B p ρ l :=
  rare_four _ _ _ b (stronger_factor u c) (fun U h e =>
    (Law.prob_mono _ (fun _ z => Subset.trans z (walls_shield _ _ _ _ _ _ _ _ _))).trans
      (v U h e)) _

theorem rich_stages :
    ∀ᶠ s : ℝ in atTop, ∃ (B r q : ℕ) (p : ℝ), Ample B ∧ 0 < p ∧ p ≤ 1/2 ∧ 16 ≤ B^r ∧
      ∀ᶠ n in atTop, RangeOK B (side n) (Gap.level B n) ∧ testLevel n+r+7 ≤ Gap.level B n ∧
      ∀ᶠ m in atTop, 0 ≤ chance s m ∧ chance s m ≤ p ∧ bounded n s m p ∧
        ∃ L : List (Indices 3 n s m), (∃ l, (table n s m).order = L ++ l) ∧
        ∀ ρ : ℝ, logSide n^q ≤ ρ*V n → ρ ≤ 1 →
          (lot n s ρ p m).prob (fun o => ¬stage B r p (ceilingW n) L o) ≤ missed B r n ∧
          (∀ k h : ℕ, ∀ d : Fin 3, (lot n s ρ p m).E (scenePrice B k h d (Conduct.obstacles p L)) ≤
            Conduct.bill B k h n s ρ d m) ∧
          Rich B p ρ L ∧
          ∀ A : ℝ, 0 ≤ A → (lot n s ρ p m).E (fun o =>
            totalTax (world n) B (testLevel n) (B^r) (fog r B p L o) A) ≤ V n * allowance A := by
  let B := max (max 100000 (81^4*320^2)) (8^111)
  have e : 100000 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have a : Ample B := (le_max_right ..).trans (le_max_left ..)
  filter_upwards [Gap.adapt e a (le_max_right ..),eventually_ge_atTop 1] with s h u
  obtain ⟨A,t,δ,hs,dt,cost⟩ := h
  have sp := lt_of_lt_of_le zero_lt_one u
  obtain ⟨p,hp,c,low⟩ := shield_rate cost.2.1 cost.2.2.1 cost.1 B A.n
  obtain ⟨q,r⟩ := cap_small A.a
  have b : 16 ≤ B^A.n := by
    have b : (16:ℝ) ≤ (B^A.n:ℕ) := by linarith [cost.2.2.2.1]
    exact_mod_cast b
  refine ⟨B,A.n,q,p,a,hp,by linarith,b,?_⟩
  filter_upwards [level_ok e A.a,eventually_ge_atTop (B^A.n),offset_fits e A.a (A.n+4),r,
    logSide_top.eventually (eventually_ge_atTop (4*(8*s/p))),logSide_top.eventually
      (eventually_ge_atTop 1)] with n g f j v w w'
  unfold Wind.offset at j
  have i : testLevel n+A.n+7 ≤ Gap.level B n := by omega
  refine ⟨g.1,i,?_⟩
  filter_upwards [select_fog g.1 A g.2 dt cost.1 (f.trans (Nat.le_add_right n 3)) hs
    hp c cost.2.1 cost.2.2.1 cost low (testLevel n),bounded_law n sp hp] with m y z
  obtain ⟨l,t',L,k,u'⟩ := y
  refine ⟨l,t',z,L,k,?_⟩
  intro ρ hρ le
  have az := u' ρ ((le_abs_self _).trans (v.2.trans hρ)) le
  have y := stage_risk g.1 i u cost l hp (by linarith) t' z
    (w.trans (le_self_pow₀ w' (by decide))) az
  refine ⟨y.1,y.2,rich u (by omega) cost az,?_⟩
  intro H hn
  rw [← vol_eq]
  exact total_mean (world n) _ _ (by omega) (by omega) hn cost.2.2.2.2.1 az

end Price
end Gap.Sync

end PD3
