module

public import PD3.SurveyDepth
public import PD3.ScheduleInitial

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Current
variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {P Q : Finset S} {x y : S} {w v : G → Bool}

/-- Read the source arc up to Q, and the arc out of the target up to P.
Both readings include the same cycles disjoint from P. -/
def observeTwo (c : Wiring S G) (P Q : Finset S) (x y : S) (w : G → Bool) :=
  (observeArc c P Q x w,observeArc c P P y w)

def pairRows (π : Equiv.Perm S) (P Q : Finset S) (x y : S) :=
  readSet π P Q x ∪ readSet π P P y

theorem two_fiber (c : Wiring S G) (a : x ∈ Q) (b : y ∈ P) (w : G → Bool) :
    Fiber c (observeTwo c P Q x y) w (exposed c (pairRows (c.perm w) P Q x y))
      (P ∪ dead (c.perm w) P) := by
  intro v
  unfold observeTwo pairRows exposed
  rw [Prod.mk.injEq,read_fiber c P a w,read_fiber c P b w,union_biUnion]
  change ((_ ∧ _) ∧ (_ ∧ _)) ↔
    (∀ i ∈ keys c P Q x w ∪ keys c P P y w, v i = w i) ∧ _
  constructor
  · rintro ⟨⟨l,k⟩,r,_⟩
    exact ⟨fun i h => (mem_union.mp h).elim (l i) (r i),k⟩
  rintro ⟨h,k⟩
  exact ⟨⟨fun i b => h i (mem_union_left _ b),k⟩,fun i b => h i (mem_union_right _ b),k⟩

def afterTwo (c : Wiring S G) (p : G → Law Bool) (P Q : Finset S)
    (x y : S) (w : G → Bool) :=
  hit (freeze c (exposed c (pairRows (c.perm w) P Q x y)) w) p (P ∪ dead (c.perm w) P)
    y (tip (c.perm w) Q x)

theorem two_exact (c : Wiring S G) (e : P ⊆ Q) (a : x ∈ P) (b : y ∈ P)
    (h : 0 < (joint p).mass w) :
    (joint p).cond (observeTwo c P Q x y) w (fun v => ind (Route.exit (c.perm v) P x = some y)) =
      afterTwo c p P Q x y w := by
  refine Eq.trans ?_ ((two_fiber c (e a) b w).arrival h y (tip (c.perm w) Q x))
  apply Law.cond_congr
  intro v hv
  have l : observeArc c P Q x v = observeArc c P Q x w := congrArg Prod.fst hv
  have r : dead (c.perm v) P = dead (c.perm w) P := congrArg Prod.fst l
  rw [read_exit e a,seen_tip l (e a),r]

theorem two_payoff (c : Wiring S G) (p : G → Law Bool) (e : P ⊆ Q) (a : x ∈ P) (b : y ∈ P)
    (F : (G → Bool) → ℝ)
    (s : ∀ v w, observeTwo c P Q x y v = observeTwo c P Q x y w → F v = F w) :
    (joint p).E (fun w => F w * ind (Route.exit (c.perm w) P x = some y)) =
      (joint p).E (fun w => F w * afterTwo c p P Q x y w) := by
  rw [← (joint p).total (observeTwo c P Q x y)]
  apply Law.congr_on
  intro w hw
  rw [← two_exact c e a b hw,← Law.cond_mul]
  apply Law.cond_congr
  intro v hv
  rw [s v w hv]

end Current

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Current
variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {P Q : Finset S} {x y : S} {w v : G → Bool}
variable {π : Equiv.Perm S} {z : S}

theorem pair_prev (e : π z ∈ pairRows π P Q x y) (a : π z ≠ x) (b : π z ≠ y) :
    z ∈ pairRows π P Q x y := by
  rcases mem_union.mp e with u|u
  · exact mem_union_left _ (read_prev u a)
  exact mem_union_right _ (read_prev u b)

theorem pair_step (e : z ∈ pairRows π P Q x y) (b : y ∈ P) :
    π z ∈ pairRows π P Q x y ∨ π z ∈ P ∨ π z = tip π Q x := by
  rcases mem_union.mp e with u|u
  · exact (read_step u).elim (fun h => .inl (mem_union_left _ h)) (fun h => .inr (.inr h))
  exact (read_step u).elim (fun h => .inl (mem_union_right _ h)) (fun h =>
    .inr (.inl (h.symm ▸ tip_pin (pin_live π b))))

theorem inputs_subset (e : P ⊆ Q) (a : x ∈ P) :
    inputs π Q x ⊆ inputs π P x := by
  have l := pin_live π a
  have h : lag π Q x ≤ lag π P x := lag_le (e l.mem)
  exact image_subset_image (range_mono (Nat.succ_le_succ h))

theorem pair_subset (e : P ⊆ Q) (a : x ∈ P) :
    pairRows π P Q x y ⊆ screen π P {x,y} := by
  intro z h
  rcases mem_union.mp h with l|l
  · rcases mem_union.mp l with k|k
    · exact mem_union_left _ k
    exact screen_inputs (by simp : x ∈ ({x,y} : Finset S)) (inputs_subset e a k)
  rcases mem_union.mp l with k|k
  · exact mem_union_left _ k
  exact screen_inputs (by simp : y ∈ ({x,y} : Finset S)) k

theorem pair_free (e : P ⊆ Q) (a : x ∈ P) (b : y ∈ P) (d : x ≠ y)
    (t : tip π Q x ∉ P) : tip π Q x ∉ pairRows π P Q x y := by
  have m : Visit π P x (tip π Q x) := by
    have l : lag π Q x ≤ lag π P x := lag_le (e (pin_live π a).mem)
    rw [tip,← iterate_succ_apply,iterate_succ_apply']
    exact (visited l).advance (by rwa [← iterate_succ_apply' π,iterate_succ_apply])
  have p : tip π Q x ∉ dead π P := by
    have q (j : ℕ) : Live π P (π^[j] x) := by
      induction j with
      | zero => exact pin_live π a
      | succ _ ih => rw [iterate_succ_apply',live_iff]; exact ih
    exact fun u => mem_dead.mp u (q (lag π Q x + 1))
  intro u
  rcases mem_union.mp u with h|h
  · have k := input_root ((mem_union.mp h).resolve_left p) (tip_pin (pin_live π (e a)))
    exact t (k.symm ▸ a)
  obtain ⟨j,hj,r⟩ := mem_image.mp ((mem_union.mp h).resolve_left p)
  have v := visited (π := π) (P := P) (x := y) (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [r] at v
  exact d (m.unique a b v)

end Current

end PD3
