module

public import PD3.SafeLeg

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j k r R : ℕ} (C : Chart 3 N G)


variable {O : Finset X} {x y z : X} {u : Coord 3}

theorem blocked_mono {A : Finset X} (e : O ⊆ A) (m : blocked C B J R O x) :
    blocked C B J R A x := by
  obtain ⟨i,k,u,d,T,t,b⟩ := m
  exact ⟨i,k,u,d,T,t,b.trans e⟩

theorem direct_osc (f : X → ℝ) (g : RangeOK B N J) (a : Ample B)
    (k : j ≤ J) (w : 2*r+R ≤ B^j)
    (l : Close (2*r) u (C.root x)) (h : ¬C.irregular B J R O x)
    (d : G.dist x y ≤ R) (m : y ∉ O) :
    |f y - C.value B O f j (anchor B j u)| ≤ osc G B j R O f x := by
  obtain ⟨z,eq,t⟩ := C.near d
  have q := t
  have y₀ : C.proj z ∉ O := eq.symm ▸ m
  have r₀ (i : ℕ) (v : i ≤ j) :
      |f y - C.value B O f i (anchor B i z)| ≤ ∑ l ∈ range i, fluct G B R O f x l := by
    induction i with
    | zero => simp [anchor,Chart.value,C.pick_free _ y₀,eq]
    | succ i ih =>
      rw [sum_range_succ]
      exact (abs_sub_le _ _ _).trans (add_le_add (ih (by omega))
        (C.transfer f g a le_rfl (by decide) (by omega) h q))
  rw [osc,sum_range_succ]
  exact (abs_sub_le _ _ _).trans (add_le_add (r₀ j le_rfl)
    (C.compare_anchor f g a le_rfl (by decide) k h q (close_anchor g.base (l.extend t w))))

theorem link (f : X → ℝ) (g : RangeOK B N J) (a : Ample B)
    (k : j ≤ J) (w : 2*r+R ≤ B^j) (b : 16 ≤ R)
    (p : port C B J R (2*r) O x y) {v : X} (d : G.dist x v ≤ 2*r)
    (u₀ : ¬blocked C B J R O v) (m : z ∉ O) (n : G.dist v z ≤ R) :
    (f y - f z)^2 ≤ 16*pathFactor B^2*charge G O f x (radius B j r R) := by
  have t := g.atScale k
  have bp : 0 < B := by linarith [g.base]
  obtain ⟨D,u,e,i,h⟩ := reroot C (by omega) x (show 2*r ≤ N/2 by omega)
  have a₀ (y l) (d : G.dist x l ≤ 2*r) (s : ¬blocked C B J R O l)
      (m : y ∉ O) (t : G.dist l y ≤ R) :
      (f y - D.value B O f j (anchor B j u))^2 ≤
        4*pathFactor B^2*charge G O f x (radius B j r R) := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (direct_osc D f g a k w
      (h _ d) (usable C e s) t m) 2).trans (osc_local C f bp d)
  have j₀ := sq_nonneg ((f y - D.value B O f j (anchor B j u)) +
    (f z - D.value B O f j (anchor B j u)))
  obtain ⟨m₁,l,d₁,s,t₁⟩ := p
  linarith only [j₀,a₀ _ _ d₁ s m₁ (t₁.trans b),a₀ _ _ d u₀ m n]

end Gap

end PD3
