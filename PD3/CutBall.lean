module

public import PD3.Tent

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



def weightedField (f : I → ℝ) (u : X → ℝ) (i : I) := f i * u (D.C.edge i).x

def test (f : I → ℝ) (u : X → ℝ) := GateCharge.spatial D.C₀ (D.weightedField f u)

def Sectioned (G : Ground X) (N : ℕ) (f : I → ℝ) :=
  (∀ i, |f i| ≤ 1) ∧ ∃ T U : Finset X, T.card ≤ 2*N^2 ∧ U.card ≤ 2*N^2 ∧
    Layout.spaced G N T U ∧ D.primitive T f ∧ D.primitive U f

def rim (G : Ground X) (x : X) (k : ℕ) :=
  univ.filter fun y => k ≤ G.dist x y ∧ G.dist x y ≤ k+1

omit [DecidableEq X] in
theorem in_rim (G : Ground X) (x y : X) (k : ℕ) :
    y ∈ rim G x k ↔ k ≤ G.dist x y ∧ G.dist x y ≤ k+1 := by simp [rim]

variable {D} {f : I → ℝ} {k : ℕ}

omit [DecidableEq I] [Fintype I] [DecidableEq X] in
theorem Sectioned.local_form (z : D.Sectioned G N f) (C : Chart 3 N G)
    (x : X) (c : 16*k < N) :
    ∃ a : X → ℝ, ∀ i, G.dist x (D.C.edge i).x ≤ k →
      f i = a (D.C.edge i).y - a (D.C.edge i).x := by
  obtain ⟨_,T,U,_,_,w,b,e⟩ := z
  have g (S : Finset X) (p : D.primitive S f) (q : Layout.remote G N S x) :
      ∃ a : X → ℝ, ∀ i, G.dist x (D.C.edge i).x ≤ k →
        f i = a (D.C.edge i).y - a (D.C.edge i).x := by
    obtain ⟨a,t⟩ := p
    have m (i : I) (l : G.dist x (D.C.edge i).x ≤ k) :
        f i = a (D.C.edge i).y - a (D.C.edge i).x := by
      refine t i (Or.inl fun r => ?_)
      have u := q _ r
      rw [C.symm] at u
      omega
    exact ⟨a,m⟩
  exact (w.or C x).elim (g T b) (g U e)

omit [DecidableEq I] [Fintype I] [DecidableEq X] in
theorem Sectioned.local_cut (z : D.Sectioned G N f) (C : Chart 3 N G)
    (e : ∀ i, D.C.edge i ∈ G.edges) (x : X) (c : 16*k < N) :
    D.primitive (rim G x k) (D.weightedField f (Tent.layer G k x)) := by
  obtain ⟨a,g⟩ := z.local_form C x c
  refine ⟨fun y => if G.dist x y ≤ k then a y else 0,fun i b => ?_⟩
  simp only [in_rim] at b
  obtain ⟨j,t⟩ := G.step x _ (e i)
  by_cases d : G.dist x (D.C.edge i).x ≤ k
  · have l : G.dist x (D.C.edge i).y ≤ k := by omega
    simp [weightedField,Tent.layer,d,l,g i d]
  have l : ¬ G.dist x (D.C.edge i).y ≤ k := by omega
  simp [weightedField,Tent.layer,d,l]

end Probe
end Gap

end PD3
