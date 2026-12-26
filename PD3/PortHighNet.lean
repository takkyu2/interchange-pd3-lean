module

public import PD3.PortNetLaw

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

open Slots Current Current.PeriodFlow MeshLift Wind
set_option synthInstance.maxSize 512
variable {s δ u low M : ℝ} {n m d t τ e : ℕ}
theorem actual_net_bound (b : 3 ≤ n)
    (g : RangeOK B (side n) J) (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/u^104) (cost : Costs B P.n u s δ) (hs : 8*P.s.u ≤ s)
    (w : Spectrum.adjust (volumeN n) B P.n i (side n) J d t τ e s low M)
    (A : Finset (Point 3 n)) (a : Fin 3) :
    (∫ ω, actualNet s a A ω ^ (e+1) ∂law 3 s) ≤
      Spectrum.flatPrice (volumeN n) (V n) B P i (side n) d t τ e s δ low M u := by
  let G := ground 3 n (by decide)
  let Z := chart 3 n (by decide)
  have h : B^P.n ≤ side n := by
    have y := (width_room g.base P.n i).1.trans w.2.2.1
    have z := w.2.2.2.1
    have : 2*d+1 ≤ lengthNeeded e d := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  have low₀ : 0 < low := w.2.2.2.2.1
  have fit := Z.fits g (by decide) (by decide) P room (P.radius ▸ h)
  have sp : 0 < s := by linarith [P.s.up]
  apply le_of_tendsto (net_limit sp a A (e+1)).2
  filter_upwards [pace_exists (bonds 3 n) G P.s P.a hs,
    (limit_size s).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/128)),
    (limit_size s).eventually (ge_mem_nhds cost.2.1),
    (limit_size s).eventually (ge_mem_nhds low₀)] with m hm hq hd ha
  obtain ⟨pace,time,small⟩ := hm
  change stepSize s m ≤ 1/128 at hq
  obtain ⟨qp,qu,sl,su,_⟩ := mesh_bounds G sp m (by linarith)
  let S := clockSchedule 3 n s m (by decide)
  let p := prior s (bonds 3 n) (bin m)
  have hp : (S.circuit.deck p).OnePoint P.a (Sparse G B 2) :=
    pace.onePoint fit (clock_windows 3 n s m (by decide) rfl time) small
  have o : S.order.map S.edge = copies (slots s m) ((sweep (bonds 3 n)).map bond) :=
    const_order _ _ _ bond
  obtain ⟨L,ln,ls,lo⟩ := copies.chunks _ _ o
  have e (i) : S.edge i ∈ G.edges :=
    mem_image.mpr ⟨i.2.1,mem_univ _,rfl⟩
  have ll (l) (hl : l ∈ L) : G.Sweep S.edge l := by
    unfold Ground.Sweep
    rw [ls l hl]
    exact cycle_edges _ _
  rw [← ln] at sl su
  rw [← vol_eq]
  have card : Fintype.card (Point 3 n) = volumeN n := by rw [Fintype.card_coe,size_eq]
  rw [← card] at w ⊢
  exact flat_joined Z S p g P room dt cost w e L ll lo.symm (equal_rate sp _ _) qp
    (qu.trans hq) (qu.trans hd) (qu.trans ha) su sl hp (sectioned_table b a) A

theorem uniform_net (e : ℕ) (b : 100000 ≤ B) (P : Profile B)
    (dt : P.a.δ = 1/u^104) (cost : Costs B P.n u s δ) (hs : 8*P.s.u ≤ s) (z : 1 ≤ s) :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∀ A : Finset (Point 3 n),
      ∀ a : Fin 3, (∫ ω, actualNet s a A ω ^ (e+1) ∂law 3 s) / V n ^ (e+1) ≤ logSide n ^ k := by
  have h : 0 < s := zero_lt_one.trans_le z
  have r : 16 ≤ B^P.n := by
    have e : (16:ℝ) ≤ (↑(B^P.n:ℕ):ℝ) := by linarith only [z,cost.2.2.2.1]
    exact_mod_cast e
  obtain ⟨k,c⟩ := due_small P e h cost.2.1 u
  refine ⟨k,?_⟩
  filter_upwards [c,eventually_ge_atTop 3,level_ok b P.a,adjust_large b P.a h r e] with n ze n₀ g t
  intro A a
  have y := actual_net_bound n₀ g.1 P g.2 dt cost hs t A a
  exact (div_le_div_of_nonneg_right y (pow_nonneg (V_pos n).le (e+1))).trans
    ((le_abs_self (due B P e s δ u n)).trans ze.2)

/-- All fixed even moments of the aggregate missed displacement, uniformly in the pins. -/
theorem net_moments :
    ∀ᶠ s : ℝ in atTop, ∀ e : ℕ, ∃ k : ℕ, ∀ᶠ n in atTop,
      ∀ A : Finset (Point 3 n), ∀ a : Fin 3,
      (∫ ω, actualNet s a A ω ^ (e+1) ∂law 3 s) / V n ^ (e+1) ≤ Real.log (side n:ℝ) ^ k := by
  let B := max (max 100000 (81^4*320^2)) (8^111)
  have b : 100000 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have a : Grid.Ample B := (le_max_right ..).trans (le_max_left ..)
  filter_upwards [adapt b a (le_max_right ..),eventually_ge_atTop 1] with s o z
  obtain ⟨P,_,_,h,t,c⟩ := o
  intro e
  exact uniform_net e b P t c h z


end Conduct
end Gap

end PD3
