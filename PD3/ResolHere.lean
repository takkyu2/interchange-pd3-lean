module

public import PD3.ResolScreen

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

abbrev observed (low : ℝ) (o : Environment I) : Probe I X :=
  {D with p := Flags.rates low o.1, w := o.2}

def loopsAt (w : I → Bool) := internal (D.C₀.perm w) D.P

/-- Any pin-free orbit meeting the inner ball stays in the outer one. -/
def sheltered (G : Ground X) (a : X) (H r : ℕ) (w : I → Bool) :=
  ∀ Y ∈ D.loopsAt w, ∀ z ∈ Y, G.dist a z.2 ≤ H → ∀ x ∈ Y, G.dist a x.2 ≤ r

variable {D} {a : X} {z : I × X} {Y : Finset (I × X)}
    {o u : Environment I} (edge : ∀ i, D.C.edge i ∈ G.edges)

omit [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] in
theorem here.symm (v : D.here G a R o u) : D.here G a R u o :=
  fun i z => ⟨(v i z).1.symm,(v i z).2.symm⟩

omit [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] in
theorem here.shrink (v : D.here G a R o u) (k : H ≤ R) : D.here G a H o u :=
  fun i z => v i (z.trans k)

omit [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] in
theorem edge_close (a : X) {x y : X} {i : I}
    (e : D.C.edge i ∈ G.edges) (b : (D.C.edge i).Touch x) (c : (D.C.edge i).Touch y)
    (k : G.dist a x ≤ H) : G.dist a y ≤ H + 1 := by
  have t := G.step a _ e
  rcases b with rfl|rfl <;> rcases c with rfl|rfl <;> omega

include edge

omit [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] in
theorem here.bits (v : D.here G a (r+1) o u) (k : G.dist a z.2 ≤ r)
    (e : (D.C.edge z.1).Touch z.2) :
    o.1 z.1 = u.1 z.1 ∧ o.2 z.1 = u.2 z.1 :=
  v _ (edge_close a (edge z.1) e (Or.inl rfl) k)

omit [Fintype X] in
theorem here.true_step (v : D.here G a (r+1) o u) (k : G.dist a z.2 ≤ r) :
    D.C₀.perm o.2 z = D.C₀.perm u.2 z := by
  obtain ⟨i,x⟩ := z
  by_cases m : (D.C₀.edge i).Touch x
  · simp [Circuit.action,(v.bits edge k m).2]
  rw [D.C₀.fixed _ _ _ m,D.C₀.fixed _ _ _ m]

theorem here.cycle (v : D.here G a (r+1) o u)
    (m : Y ∈ D.loopsAt o.2) (b : ∀ x ∈ Y, G.dist a x.2 ≤ r) :
    Y ∈ D.loopsAt u.2 := by
  have e := fun x h => v.true_step edge (b x h)
  obtain ⟨j,t,k,g⟩ := internal_iff.mp m
  have l := (closed_eq e).mp t
  refine internal_iff.mpr ⟨l.sub_dead (disjoint_of_subset_right j (dead_disjoint ..)),l,k,?_⟩
  exact fun W d i => g W d ((closed_eq (fun z p => e z (d p))).mpr i)

theorem here.hidden (v : D.here G a (r+1) o u)
    (t : D.sheltered G a H r o.2) (k : G.dist a z.2 ≤ H)
    (j : z ∈ (D.wired o.2).unmarked) : z ∈ (D.wired u.2).unmarked := by
  obtain ⟨Y,⟨m,h⟩,_⟩ := one_cycle j
  exact (internal_iff.mp (v.cycle edge m (t Y m z h k))).1 h

theorem here.unmarked_iff (v : D.here G a (r+1) o u)
    (t : D.sheltered G a H r o.2) (p : D.sheltered G a H r u.2) (k : G.dist a z.2 ≤ H) :
    z ∈ (D.wired o.2).unmarked ↔ z ∈ (D.wired u.2).unmarked :=
  ⟨v.hidden edge t k,v.symm.hidden edge p k⟩

end Probe
end Gap

end PD3
