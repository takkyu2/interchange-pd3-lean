module

public import PD3.FlexibleCover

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

theorem ray_energy (D : Probe I X) (a : D.Active)
    (g : RangeOK B N J) (b : Ample B) (h : B^n ≤ N)
    (edges : ∀ i, D.C.edge i ∈ G.edges)
    (L W : List (List I)) (l : ∀ i ∈ L, G.Sweep D.C.edge i) (o : D.C.order = L.flatten)
    (w : ∀ i ∈ W, G.Sweep D.C.edge i) {m : List I} (e : D.C.order = W.flatten ++ m)
    (u : ∀ i, (D.p i).mass true = q) (hq : 0 ≤ q) (v : q ≤ 1/2)
    (hs : L.length*q ≤ s) (hd : 0 < d) (hw : d ≤ W.length*q)
    (r : 4*reach B (B^n) j < N) (y : ball G D.x (2*reach B (B^n) j) ⊆ D.B)
    {z : Coord 3} (line : ray Z z (reach B (B^n) j) ⊆ D.A)
    (o₀ : D.x ∉ D.A) (o₁ : D.z ∉ D.P)
    (c₀ : (G.edges.card:ℝ)*q*D.fires D.C.order ≤ 1)
    (f : Frequent G (reach B (B^n) j) (width B (B^n) j) (D.bad Z B J (B^n) W.flatten)) :
    D.h D.z ≤ penalty B n j s d := by
  rcases (D.h_unit a D.z).1.eq_or_lt with e₀|e₀
  · rw [← e₀]
    exact Real.sqrt_nonneg _
  have bp : 0 < B := by linarith [g.base]
  have nn : 0 < B^n := pow_pos bp _
  have br : B^n ≤ width B (B^n) j :=
    (show B^n ≤ factor B*B^n by have := base_width (B := B) nn; omega).trans
      (Nat.le_mul_of_pos_right _ (pow_pos bp j))
  have c := D.control a L l o hq v u hs c₀
  have k := D.static_bound a c W w e hq u v hd hw
  obtain ⟨U,w₁,r₁,d₁,u₁,k₁⟩ := D.select_centers Z g (pow_le_width nn j) br le_rfl f
    (D.high_spans Z edges y o₁) (D.high_nonempty o₁ a e₀)
  obtain ⟨V,w₂,r₂,_,u₂,k₂⟩ := D.select_centers Z g (pow_le_width nn j) br le_rfl f
    (wide_ray Z z r) ⟨_,ray_start Z z _⟩
  have y₁ := D.high_average Z a g b h o₁ c d₁ w₁ u₁ k₁
  have y₂ := D.pin_average Z a g b h o₀ (w₂.trans line) u₂ k₂
  rw [r₁,Nat.cast_pow,Nat.cast_ofNat] at y₁
  rw [r₂,Nat.cast_pow,Nat.cast_ofNat] at y₂
  have K := mul_le_mul_of_nonneg_left k (budget_pos bp n).le
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (by positivity),ceiling]
  linarith only [y₁,y₂,K]

end Gap

end PD3
