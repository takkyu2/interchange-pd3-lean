module

public import PD3.ResolCloud
public import PD3.ScheduleGap

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


open Current.Resol

open Spectrum Canopy Alarm Wind

variable [Nonempty X] {q ρ gap Z t : ℝ} {i k T U : ℕ}
    (C : Chart 3 N G) (S : Scales) {f : I → ℝ}

include C in
theorem sweep_stage
    (g : RangeOK S.B N J) (P : Profile S.B) (room : Room P.a J k)
    (dt : P.a.δ = 1/t^104) (cost : Costs S.B S.m t S.s S.δ)
    (b : S.ready N J) (y : S.withinRange N T)
    (edges : ∀ i, D.C.edge i ∈ G.edges)
    (L : List (List I)) (l : ∀ i ∈ L, G.Sweep D.C.edge i) (o : D.C.order = L.flatten)
    (rates : ∀ i, (D.p i).mass true = q) (hq : 0 < q) (v : q ≤ 1/128) (qd : q ≤ S.δ)
    (ql : q ≤ S.low) (hs : L.length*q ≤ S.s) (sl : S.s/2 ≤ L.length*q)
    (one : (D.C₀.deck D.p).OnePoint P.a (Sparse G S.B 2))
    (sect : D.Sectioned G N f) (ax : D.Axial G N f) (line : D.PinSpan G N S.r S.d)
    (hi : capacity P.a S.i ≤ ρ * vol X) (hρ : ρ ∈ Set.Icc 0 1)
    (cut : S.M ≤ U) (middle : D.gapMass ρ S.M U ≤ gap)
    (rev : ∀ A, (addPins D A).imbalance G T f ≤ Z) :
    D.pinBand ρ G f T ≤ S.demand (vol X) N T gap + 2*S.Q*Z := by

  obtain ⟨ht,hd,ds,st,pc,lc⟩ := cost
  obtain ⟨level,rsize,hp,hb,tp,ep,fit,ab,space,tg,hg,gm⟩ := b
  obtain ⟨W,w,⟨m,hm⟩,wl,wu⟩ := partial_sweeps D.C L l o hq qd (by linarith)
  have ht' (x : X) := (hot_price C D.C D.p rates hq.le v L W l o
    ((mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 256)).trans st) w wu x).trans lc
  have r := width_room g.base S.m S.i
  have a : proper N S.B J S.j S.R S.r q :=
    ⟨g,P.ample,level,rsize,r.1,r.2,hq.le⟩
  have ij : S.i ≤ J := by unfold Scales.j Wind.offset at level; omega
  have sp : 0 ≤ S.s := (mul_nonneg (Nat.cast_nonneg _) hq.le).trans hs
  have u := D.cloud_mean C g P.a room ht ij dt edges one pc ht' hi hρ.2
  have h : W.flatten.Nodup := (List.nodup_append.mp (hm ▸ D.C.nodup)).1
  have out := D.outliers_le hq.le ql hp L W l o w h hs wl (Fine.edges_card G)
  have sz := flag_mean D.C L l o hq.le hp hs (Fine.edges_card G)
  have t : 0 < S.span := Nat.add_pos_left Nat.one_pos _
  have win : 2*S.H+2+2*S.span ≤ S.O := le_rfl
  have k₀ : 0 ≤ S.K := by unfold Scales.K; positivity
  exact D.stage C a sect tp ep line fit ab ax y.1 y.2.1 y.2.2 space
    (k := S.k) le_rfl hm edges k₀ hp hb tg hg (Nat.le_add_right ..) gm ql rates
    v L l o hs win t (Nat.le_add_left ..) hρ cut out middle u sz rev

end Probe
end Gap

end PD3
