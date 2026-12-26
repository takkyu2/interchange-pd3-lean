module

public import PD3.ThinRay
public import PD3.SharpAverage

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap
namespace Wind
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (S : Schedule I X) (p : I → Law Bool)
  {A U : Finset X} {x : X} {M : ℕ} {w : I → Bool}
  {G : Ground X} {N B J j R r d t : ℕ} (Z : Chart 3 N G)
  {K low q s δ : ℝ} {l tail : List I}
open Probe.Layout

open Canopy Alarm
variable {k i n : ℕ} {u : ℝ} [Nonempty X]

include Z in
theorem schedule_roam (g : RangeOK B N J)
    (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/u^104) (cost : Costs B P.n u s δ)
    (tp : Moving.Top N t)
    (level : offset P.n i ≤ J) (sz : 16 ≤ B^P.n)
    (edges : ∀ i, S.edge i ∈ G.edges)
    (L : List (List I)) (l : ∀ i ∈ L, G.Sweep S.edge i) (o : S.order = L.flatten)
    (rates : ∀ i, (p i).mass true = q) (hq : 0 < q) (v : q ≤ 1/128) (qd : q ≤ δ)
    (hp : 0 < low) (hb : low ≤ 1/2) (ql : q ≤ low) (hs : L.length*q ≤ s) (sl : s/2 ≤ L.length*q)
    (one : (S.circuit.deck p).OnePoint P.a (Sparse G B 2))
    (b : ball G x (2*d) ⊆ U)
    (m : width B (B^P.n) i ≤ d) (dn : 4*d < N)
    (line : (M:ℝ)*((2*d+1:ℕ):ℝ) ≤ vol X/16) (sp : (M:ℝ)*capacity P.a i ≤ vol X/2) :
    (joint p).prob (fun w => roam x U M (S.spatial w) ∧
        (orbitIn univ (S.spatial w) x).card ≤ M) ≤
    4 * ((8 * anchorLoss B (offset P.n i) (B^P.n) (width B (B^P.n) i) t (32*s/low) low / d) *
      (joint p).prob (fun w => roam x U M (S.spatial w)) +
      depthCost B (B^P.n) N i ((u^104)^2) + badFlags (vol X) s δ low) := by
  let ν := chooseSet X (capacity P.a i/vol X)
  let D := fun w => orbitIn univ (S.spatial w) x
  let μ := uniform (bases N)
  have ij : i ≤ J := by unfold offset at level; omega
  have pos := P.a.N_pos.trans_le (mult_bounds P.a i).2.2.1
  have hv : capacity P.a i ≤ vol X := by
    linarith only [capacity_half Z g room ij,pos]
  have a := (joint p).mono fun w =>
    thin_mixed Z pos.le hv line (show 0 < N by omega) sp (D w) (roam x U M (S.spatial w))
  rw [Law.const_mul,Law.swap (joint p) μ] at a
  have c (y : bases N) := average_roam S p Z (M := M) (ray Z y.val d) g P room dt cost
    tp level sz edges L l o rates hq v qd hp hb ql hs sl one b (wide_ray Z _ dn)
    ⟨_,ray_start Z _ d⟩ m (by omega)
  have e := μ.mono c
  rw [Law.const] at e
  have u := a.trans (le_trans (le_of_eq (Law.congr _ fun x => Law.swap _ ν _)) e)
  simp only [Law.prob,D] at u ⊢
  linarith only [u]

end Wind
end Gap

end PD3
