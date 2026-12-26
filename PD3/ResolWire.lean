module

public import PD3.ResolHere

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

theorem bare_row (z : I × X) (g : I × X → ℝ) :
    transition D.bare D.p g z = (D.p z.1).E fun b =>
      g (D.C₀.perm (blend D.locked D.w (fun _ => b)) z) := by
  obtain ⟨i,x⟩ := z
  rw [← joint_eval]
  apply Law.congr
  intro w
  change g (D.C₀.perm (blend D.locked D.w w) (i,x)) = _
  simp [Circuit.action,blend]

omit [Fintype X] in
theorem exposed_at (i : I) (Y : Finset (I × X)) :
    i ∈ exposed D.C₀.wiring Y ↔ ∃ x, (D.C.edge i).Touch x ∧ (i,x) ∈ Y := by
  rw [exposed_iff]
  constructor
  · rintro ⟨⟨j,x⟩,e,f⟩
    change (if (D.C.edge j).Touch x then some j else none) = some i at f
    split at f
    · obtain rfl := Option.some.inj f
      exact ⟨x,‹_›,e⟩
    contradiction
  rintro ⟨x,e,d⟩
  exact ⟨(i,x),d,by change (if (D.C.edge i).Touch x then some i else none) = _; rw [ite_eq_left e]⟩

variable {D} {a : X} {z : I × X} {Y : Finset (I × X)}
    {o u : Environment I} (edge : ∀ i, D.C.edge i ∈ G.edges)

include edge in
theorem here.events_iff (v : D.here G a (r+1) o u) (b : G.dist a z.2 ≤ r) :
    z ∈ D.events o.1 ↔ z ∈ D.events u.1 := by
  simp only [events,mem_union,in_slit]
  by_cases c : (D.C.edge z.1).Touch z.2
  · rw [(v.bits edge b c).1]
  simp [c]

variable (v : D.here G a (r+1) o u) (k : H+1 ≤ r)
    (t : D.sheltered G a (H+1) r o.2) (s : D.sheltered G a (H+1) r u.2)
include edge v k t s

omit k in
theorem here.lock_iff (b : G.dist a z.2 ≤ H) (e : (D.C.edge z.1).Touch z.2) :
    z.1 ∈ (D.wired o.2).locked ↔ z.1 ∈ (D.wired u.2).locked := by
  rw [locked,locked,D.exposed_at,D.exposed_at]
  apply exists_congr
  intro x
  exact and_congr_right fun c =>
    v.unmarked_iff edge t s (z := (z.1,x)) (edge_close a (edge z.1) e c b)

theorem here.row_equal (b : G.dist a z.2 ≤ H) (low : ℝ) (g : I × X → ℝ) :
    transition (D.observed low o).bare (Flags.rates low o.1) g z =
      transition (D.observed low u).bare (Flags.rates low u.1) g z := by
  obtain ⟨i,x⟩ := z
  change transition (D.observed low o).bare (D.observed low o).p _ _ =
    transition (D.observed low u).bare (D.observed low u).p _ _
  rw [bare_row,bare_row]
  change (Flags.rates low o.1 i).E (fun b =>
    g (D.C₀.perm (blend (D.wired o.2).locked o.2 (fun _ => b)) (i,x))) =
    (Flags.rates low u.1 i).E (fun b =>
    g (D.C₀.perm (blend (D.wired u.2).locked u.2 (fun _ => b)) (i,x)))
  by_cases c : (D.C.edge i).Touch x
  · have e : i ∈ (D.wired o.2).locked ↔ i ∈ (D.wired u.2).locked :=
      v.lock_iff edge t s (z := (i,x)) b c
    have q := v.bits edge (z := (i,x)) (b.trans (by omega)) c
    simp only at q
    simp only [Flags.rates,q.1]
    exact Law.congr _ fun _ => by simp [Circuit.action,blend,e,q.2]
  simp only [D.C₀.fixed _ _ _ c,Law.const]

theorem here.agree_on (low : ℝ) :
    (D.observed low o).near G a H o.1 (D.observed low u) u.1 := by
  intro z b
  refine ⟨?_,v.events_iff edge (b.trans (by omega)),v.row_equal edge k t s b low⟩
  change z ∈ D.P ∪ (D.wired o.2).unmarked ↔ z ∈ D.P ∪ (D.wired u.2).unmarked
  rw [mem_union,mem_union,v.unmarked_iff edge t s (b.trans (by omega))]

end Probe
end Gap

end PD3
