module

public import PD3.DepthPrice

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
  (S : Schedule I X) (p : I → Law Bool) {q t m : ℝ}

/-- Add a prescribed set and an anchor to the random pins. -/
def probe (A : Finset X) (x : X) (o : SampleSpace I X) :=
  Probe.mk S p (A ∪ o.1) univ x o.2

def dark (A : Finset X) (x : X) (o : SampleSpace I X) :=
  slice S.circuit.first (probe S p A x o).unmarked

/-- Every input on a pin-free cycle passes the sparse pin test. The
extra deterministic sites need not avoid the random pins. -/
theorem dark_test {T A : Finset X} {x : X} {o : SampleSpace I X}
    (d : T ⊆ dark S p A x o) : markedTest S T T o := by
  let D := probe S p A x o
  let R := face S.circuit.first o.1
  let U := face S.circuit.first T
  have a : R ⊆ D.P := image_subset_image
    (fun _ h => mem_insert_of_mem (mem_union_right _ h))
  intro z h
  have y : z ∈ D.unmarked := by
    obtain ⟨u,b,rfl⟩ := mem_image.mp h
    exact (in_slice ..).mp (d b)
  have g := pin_live D.truePerm (mem_union_left R h)
  have e : Current.tip D.truePerm (U ∪ R) z ∈ D.unmarked :=
    (D.same_dead z (lag D.truePerm (U ∪ R) z + 1)).mpr y
  have w : Current.tip D.truePerm (U ∪ R) z ∉ R :=
    fun k => disjoint_left.mp (dead_disjoint _ _) (a k) e
  change Route.exit D.truePerm (U ∪ R) z ∈ (U \ R).image some
  rw [exit_tip g]
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨(mem_union.mp (tip_pin g)).resolve_right w,w⟩)

variable [Nonempty X]

theorem dark_price (a : Levels) (sp : Finset X → Prop)
    (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (few : FewExceptions a sp) (one : (S.circuit.deck p).OnePoint a sp)
    (hn : a.N₀ ≤ m) (hv : m ≤ vol X)
    (A : Finset X) (x : X) (T : Finset X) (ht : sp T) (hk : Levels.count T.card a.δ ≤ m) :
    (rateLaw X p m).prob (fun o => T ⊆ dark S p A x o) ≤ (a.δ/2)^T.card := by
  by_cases b : T.card = 0
  · rw [b,pow_zero]; exact (Law.prob_mem ..).2
  refine ((rateLaw X p m).prob_mono (fun _ h => dark_test S p (A := A) (x := x) (T := T) h)).trans ?_
  rw [marked_price]
  refine ((S.circuit.deck p).sparse_subtest a sp size few one hn hv T ht hk T subset_rfl).trans_eq ?_
  rw [mul_div_cancel_right₀ _ (by exact_mod_cast b : (T.card:ℝ) ≠ 0)]

end Wind
end Gap

end PD3
