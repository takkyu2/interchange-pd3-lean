module

public import PD3.PowerLoss

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  {l : List I} {h : I → Bool} {f : I → ℝ}
  {q : ℝ} {s δ : ℝ}
open Probe Probe.Layout

variable (C : Chart 3 N G) (D : Probe I X) {n : ℕ} {tail : List I}
open Canopy Alarm Wind
variable {k i : ℕ} {u : ℝ}
variable [Nonempty X] (S : Schedule I X) (p : I → Law Bool)
open Current.PeriodFlow

def flatPrice (n : ℕ) (V : ℝ) (B : ℕ) (P : Profile B) (i N d t τ e : ℕ)
    (s δ low M u : ℝ) :=
  (pinLimit P.a i (lengthNeeded e d) 0+1)^(e+1) *
    (2*(1+totalBill n V B P.n i N d t τ e s δ low M u))

include C in
theorem flat_high
    (g : RangeOK B N J) (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/u^104) (cost : Costs B P.n u s δ)
    (w : adjust (Fintype.card X) B P.n i N J d t τ e s low M)
    (edges : ∀ i, S.edge i ∈ G.edges)
    (L : List (List I)) (l : ∀ i ∈ L, G.Sweep S.edge i) (o : S.order = L.flatten)
    (rates : ∀ i, (p i).mass true = q) (hq : 0 < q) (v : q ≤ 1/128) (qd : q ≤ δ)
    (ql : q ≤ low) (hs : L.length*q ≤ s) (sl : s/2 ≤ L.length*q)
    (one : (S.circuit.deck p).OnePoint P.a (Sparse G B 2))
    (sect : ∀ D : Probe I X, D.C = S → D.Sectioned G N f)
    (A : Finset X) :
    (joint p).E (fun z => scatter (turn S z) A (PeriodFlow.block S z (row S.circuit.wiring
      (GateCharge.spatial S.circuit f) z)) ^ (e+1)) ≤
    flatPrice (Fintype.card X) (vol X) B P i N d t τ e s δ low M u := by
  obtain ⟨U,inc,h,b⟩ := select_high C S p g P room dt cost w edges L l o rates hq v qd ql
    hs sl one sect A
  have size : ((U \ A).card:ℝ)+1 ≤ pinLimit P.a i (lengthNeeded e d) 0+1 := by
    rw [card_sdiff_of_subset inc,Nat.cast_sub (card_le_card inc)]
    unfold pinLimit at h ⊢
    push_cast
    linarith only [h]
  have nn := pin_rate P.a i (lengthNeeded e d)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (pow_nonneg nn (e+1)))
  rw [← Law.const_mul]
  refine Law.mono _ fun z => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (scatter_nonneg ..)
    ((coarsen _ (turn S z) inc size).trans
      (mul_le_mul_of_nonneg_left (spatial_scatter S z U _) nn)) _

end Spectrum
end Gap

namespace MeshLift
open Slots Current Current.PeriodFlow Grid
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m : ℕ}

open Gap Gap.Wind
variable {B J k i d t τ e : ℕ} {u δ low M : ℝ}

theorem actual_high (b : 3 ≤ n)
    (g : RangeOK B (side n) J) (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/u^104) (cost : Costs B P.n u s δ) (hs : 8*P.s.u ≤ s)
    (w : Spectrum.adjust (volumeN n) B P.n i (side n) J d t τ e s low M)
    (A : Finset (Point 3 n)) (a : Fin 3) :
    (∫ ω, actualScatter s a A ω ^ (e+1) ∂law 3 s) ≤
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
  apply le_of_tendsto (power_limit sp a A (e+1)).2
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
  exact Spectrum.flat_high Z S p g P room dt cost w e L ll lo.symm (equal_rate sp _ _) qp
    (qu.trans hq) (qu.trans hd) (qu.trans ha) su sl hp (sectioned_table b a) A

end MeshLift

end PD3
