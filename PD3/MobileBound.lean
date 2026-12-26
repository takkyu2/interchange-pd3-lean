module

public import PD3.RayEnergy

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

theorem mobile_bound (D : Probe I X) (a : D.Active)
    (g : RangeOK B N J) (b : Ample B) (h : B^n ≤ N)
    (edges : ∀ i, D.C.edge i ∈ G.edges)
    (L W : List (List I)) (l : ∀ i ∈ L, G.Sweep D.C.edge i) (o : D.C.order = L.flatten)
    (w : ∀ i ∈ W, G.Sweep D.C.edge i) {m : List I} (e : D.C.order = W.flatten ++ m)
    (u : ∀ i, (D.p i).mass true = q) (hq : 0 ≤ q) (v : q ≤ 1/2)
    (hs : L.length*q ≤ s) (hd : 0 < d) (hw : d ≤ W.length*q)
    (r : 4*reach B (B^n) j < N) (y : ball G D.x (2*reach B (B^n) j) ⊆ D.B)
    {b₀ : Coord 3} (z : ray Z b₀ (reach B (B^n) j) ⊆ D.A) :
    likelihood D.C D.p D.A D.B D.x D.w ≤
      penalty B n j s d + ind (D.x ∉ D.A ∧ ¬Frequent G (reach B (B^n) j)
        (width B (B^n) j) (D.bad Z B J (B^n) W.flatten)) +
        (G.edges.card:ℝ)*q*D.fires D.C.order := by
  have hp : 0 ≤ penalty B n j s d := Real.sqrt_nonneg _
  have hm := mul_nonneg (mul_nonneg (Nat.cast_nonneg G.edges.card) hq) (D.fires_nonneg D.C.order)
  change ind (D.x ∉ D.A ∧ D.z ∉ D.P) * D.h D.z ≤ _
  by_cases x : D.x ∉ D.A ∧ D.z ∉ D.P
  case neg =>
    rw [ind_false x,zero_mul]
    exact add_nonneg (add_nonneg hp (ind_mem _).1) hm
  rw [ind_true x,one_mul]
  by_cases t : (G.edges.card:ℝ)*q*D.fires D.C.order ≤ 1
  case neg =>
    exact (D.h_unit a D.z).2.trans ((not_le.mp t).le.trans
      (le_add_of_nonneg_left (add_nonneg hp (ind_mem _).1)))
  refine le_add_of_le_of_nonneg ?_ hm
  by_cases f : Frequent G (reach B (B^n) j) (width B (B^n) j) (D.bad Z B J (B^n) W.flatten)
  case neg =>
    rw [ind_true ⟨x.1,f⟩]
    exact (D.h_unit a D.z).2.trans (le_add_of_nonneg_left hp)
  refine le_add_of_le_of_nonneg ?_ (ind_mem _).1
  exact ray_energy Z D a g b h edges L W l o w e u hq v hs hd hw r y z x.1 x.2 t f

end Gap

end PD3
