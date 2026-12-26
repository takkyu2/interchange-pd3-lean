module

public import PD3.WindTuning

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Wind
open Current Canopy Alarm

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  (S : Schedule I X) (p : I → Law Bool) {q low K s δ : ℝ}

open Probe Probe.Layout Real
variable {f : I → ℝ} {d t τ : ℕ} {l m : List I} (D : Probe I X)

variable [Nonempty X] {u : ℝ}

include C in
theorem select_energy
    (g : RangeOK B N J) (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/u^104) (cost : Costs B P.n u s δ)
    (w : tuned B P.n i N J d t τ s low)
    (edges : ∀ i, S.edge i ∈ G.edges)
    (L : List (List I)) (l : ∀ i ∈ L, G.Sweep S.edge i) (o : S.order = L.flatten)
    (rates : ∀ i, (p i).mass true = q) (hq : 0 < q) (v : q ≤ 1/128) (qd : q ≤ δ)
    (ql : q ≤ low) (hs : L.length*q ≤ s) (sl : s/2 ≤ L.length*q)
    (one : (S.circuit.deck p).OnePoint P.a (Sparse G B 2))
    (sect : ∀ D : Probe I X, D.C = S → D.Sectioned G N f)
    (A : Finset X) :
    ∃ U : Finset X, A ⊆ U ∧ (U.card:ℝ) ≤ pinLimit P.a i d A.card ∧
      (joint p).E (measured S.circuit.wiring (face S.circuit.first U)
        (GateCharge.spatial S.circuit f)) ≤ tunedBill (vol X) B P.n i N d t τ s δ low := by
  obtain ⟨ht,hd,ds,st,pc,lc⟩ := cost
  obtain ⟨level,b,c,z,hp,hb,tp,ep,ab⟩ := w
  obtain ⟨W,y,⟨m,hm⟩,wl,wu⟩ := partial_sweeps S L l o hq qd (by linarith)
  have ht' (x : X) := (hot_price C S p rates hq.le v L W l o
    ((mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 256)).trans st) y wu x).trans lc
  let x := Classical.arbitrary X
  obtain ⟨Y,sz,ok⟩ := choose_pins C S p W.flatten (diagonal C d ∪ A) x g P.a room ht
    (show i ≤ J from by unfold offset at level; omega) dt edges one pc ht'
  let U := insert x (diagonal C d ∪ A ∪ Y)
  let F := probe S p (diagonal C d ∪ A) x (Y,fun _ => false)
  have size := added_size C P.a i d A Y x sz
  have span : F.PinSpan G N (width B (B^P.n) i) d := F.line_span C c z
    (fun _ h => mem_insert_of_mem (mem_union_left _ (mem_union_left _ h)))
  have r := width_room g.base P.n i
  have a : proper N B J (offset P.n i) (B^P.n) (width B (B^P.n) i) q :=
    ⟨g,P.ample,level,b,r.1,r.2,hq.le⟩
  refine ⟨U,fun _ h => mem_insert_of_mem (mem_union_left _ (mem_union_right _ h)),size,?_⟩
  exact remove_flags C F a (sect F rfl) tp ep span L W l o y hm edges hs wl hq.le hp hb ql
    rates ab ok

end Wind
end Gap

end PD3
