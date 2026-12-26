module

public import PD3.InitialReturn

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap

open Canopy Alarm
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  {G : Ground X} {N B J k n j R : ℕ} (Z : Chart 3 N G) {q d s t : ℝ}
  (C : Schedule I X) (p : I → Law Bool)

theorem observe_more (A U : Finset X) (x : X) (w : I → Bool) :
    explored C A U x w ⊆ explored C A univ x w := by
  let Q := stop C A univ x
  have d : Q ⊆ stop C A U x := by simp [Q,stop,face]
  have a := pin_live (C.circuit.perm w) (show root C x ∈ Q from mem_union_left _ (start C A x))
  have b : lag (C.circuit.perm w) (stop C A U x) (root C x) ≤
      lag (C.circuit.perm w) Q (root C x) := lag_le (d a.mem)
  exact union_subset_union (Subset.refl _) (image_subset_image (range_mono (Nat.succ_le_succ b)))

set_option maxHeartbeats 550000 in
theorem flexible_cover (g : RangeOK B N J) (e : ∀ i, C.edge i ∈ G.edges)
    (x : X) (F : Finset X) (l : List I) (p₀ : 0 ≤ q)
    (U : (I → Bool) → Finset X) (m : ℝ) :
    let H (o : SampleSpace I X) :=
      obstacles C F univ x o ∪ hot G (B^n) q C l o.2
    (rateLaw X p m).prob (fun o => x ∉ F ∪ o.1 ∧
      ¬Frequent G R (width B (B^n) j)
        ((Probe.mk C p (F ∪ o.1) (U o.2) x o.2).bad Z B J (B^n) l)) ≤
    (rateLaw X p m).prob (fun o => x ∉ F ∪ o.1 ∧
      ¬Frequent G R (width B (B^n) j) (red Z B J (B^n) (H o))) := by
  intro H
  apply Law.prob_mono
  rintro o ⟨a,b⟩
  refine ⟨a,fun h => b fun T y z hz => ?_⟩
  obtain ⟨u,v,r,c⟩ := h T y z hz
  refine ⟨u,v,r,fun k => c ?_⟩
  let D := Probe.mk C p (F ∪ o.1) (U o.2) x o.2
  refine red_mono Z ?_ (bad_atom Z D g p₀ e l u k)
  apply union_subset_union _ (Subset.refl _)
  intro y hy
  exact (in_slice ..).mpr (observe_more C (F ∪ o.1) (U o.2) x o.2 ((in_slice ..).mp hy))

end Gap

end PD3
