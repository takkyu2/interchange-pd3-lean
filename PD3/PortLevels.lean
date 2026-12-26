module

public import PD3.PortStage

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

open Wind CurrentBand Slots MeshLift
set_option synthInstance.maxSize 512
variable {n m h : ℕ} {s q t ρ M : ℝ}

open Current
variable {d : Fin 3} {o : draw n s m} {l l' : List (Indices 3 n s m)}

theorem stages :
    ∀ᶠ s : ℝ in atTop, ∃ (B r q : ℕ) (p : ℝ), Ample B ∧ 0 < p ∧ p ≤ 1/2 ∧ 16 ≤ B^r ∧
      ∀ᶠ n in atTop, RangeOK B (side n) (Gap.level B n) ∧ testLevel n+r+7 ≤ Gap.level B n ∧
      ∀ᶠ m in atTop, 0 ≤ chance s m ∧ chance s m ≤ p ∧ bounded n s m p ∧
        ∃ L : List (Indices 3 n s m), (∃ l, (table n s m).order = L ++ l) ∧
        ∀ ρ : ℝ, logSide n^q ≤ ρ*V n → ρ ≤ 1 →
          (lot n s ρ p m).prob (fun o => ¬stage B r p (ceilingW n) L o) ≤ missed B r n ∧
          (∀ k h : ℕ, ∀ d : Fin 3, (lot n s ρ p m).E (scenePrice B k h d (obstacles p L)) ≤
            bill B k h n s ρ d m) ∧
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
  refine ⟨y.1,y.2,?_⟩
  intro H hn
  rw [← vol_eq]
  exact total_mean (world n) _ _ (by omega) (by omega) hn cost.2.2.2.2.1 az

end Conduct
end Gap

end PD3
