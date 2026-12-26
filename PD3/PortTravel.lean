module

public import PD3.PortShield
public import PD3.CenterCycle

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

open Current
variable (D : Probe I X) {ψ : X → X} {Z : Finset X} {l m : List I}
  {h : I → Bool} {K q : ℝ} {u : I × X → ℝ} {z : I × X}

def travel (G : Ground X) (B k : ℕ) (O : Finset X) (u : I × X → ℝ) (x : X) :=
  12*((D.nearby u G (reach B k) x)^2 + street G B k O (D.potentialAt u) x)

theorem travel_nn (G : Ground X) (B k : ℕ) (O : Finset X) (u : I × X → ℝ) (x : X) :
    0 ≤ travel D G B k O u x :=
  mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (street_nn ..))

theorem travel_width (b : 100000 ≤ B) (d : 16 ≤ B^r) (e : k = i+1+r) :
    2*width B (B^r) i + 1 + B^r ≤ width B (B^r) (i+1) ∧
    width B (B^r) (i+1) ≤ reach B k := by
  have t := width_above (show 0 < B by omega) (show 0 < B^r by omega) i
  have g := grow_width b (B^r) i
  unfold reach radius
  rw [e,ray_scale]
  omega

theorem approach (g : RangeOK B N J) (a : Ample B) (m₀ : k+4 ≤ J)
    (b : 16 ≤ B^r) (e : k = i+1+r) (hq : 0 ≤ q) (edges : ∀ i, D.C.edge i ∈ G.edges)
    (v : accessible C B J i (B^r) (barriers D G l K h) (canopy D G l K q (B^r) h) ψ z.2)
    (o : z ∉ D.unmarked) (dy : G.dist z.2 y ≤ 1)
    (f : ∃ t, visitFree C B J (B^r) (canopy D G l K q (B^r) h) (D.truePerm^[t] z))
    (u : I × X → ℝ) :
    (u z-D.potentialAt u (ψ y))^2 ≤ travel D G B k (barriers D G l K h) u z.2 := by
  let w := D.truePerm^[Nat.find f] z
  have t : w ∉ D.unmarked := mt (D.same_dead _ _).mp o
  have s := Nat.find_spec f
  obtain ⟨x,p,j,_,n,c⟩ := safe_foot C D g hq edges s t
  have p₁ := before_exit C D edges v (Nat.find f) (fun _ l => Nat.find_min f l)
  obtain ⟨w₁,w₂⟩ := travel_width g.base b e
  have d : G.dist z.2 w.2 ≤ 2*width B (B^r) i + 1 := p₁ _ le_rfl
  have v₁ := D.local_path u (G := G) (x := z.2) (z := z) (r := reach B k) (n := Nat.find f)
    fun i hi => (p₁ i hi.le).trans (by omega)
  have v₂ := D.local_path u (G := G) (x := z.2) (z := (D.i₀,x)) (r := reach B k) (n := j)
    fun i hi => (C.triangle d (c i hi.le)).trans (by omega)
  rw [n] at v₂
  have v₃ := street_link C g a m₀ b (roof ..) v e (D.potentialAt u)
    (dy.trans (by omega)) (d.trans (by omega)) s p (c 0 (Nat.zero_le _))
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) v₁ 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) v₂ 2
  rw [sq_abs] at h₁ h₂
  change (u w-u z)^2 ≤ _ at h₁
  change (u w-D.potentialAt u x)^2 ≤ _ at h₂
  unfold travel
  linarith only [Probe.three_sq (u z) (D.potentialAt u (ψ y)) (u w) (D.potentialAt u x),
    sq_nonneg (D.nearby u G (reach B k) z.2),h₁,h₂,v₃]


theorem inside (g : RangeOK B N J) (a : Ample B) (m₀ : k+4 ≤ J)
    (b : 16 ≤ B^r) (e : k = i+1+r) (edges : ∀ i, D.C.edge i ∈ G.edges)
    (v : accessible C B J i (B^r) O Z ψ z.2)
    (dy : G.dist z.2 y ≤ 1)
    (f : ¬∃ t, visitFree C B J (B^r) Z (D.truePerm^[t] z))
    {w : I × X} (d : ∃ n, D.truePerm^[n] z = w) (u : I × X → ℝ) :
    (u z-D.potentialAt u (ψ y) - (u w-D.potentialAt u (ψ w.2)))^2 ≤
      travel D G B k O u z.2 := by
  obtain ⟨n,rfl⟩ := d
  have p := trapped C D edges v f
  obtain ⟨w₁,w₂⟩ := travel_width g.base b e
  have q := D.local_path u (x := z.2) (z := z) (n := n) (G := G) (r := reach B k)
    fun i _ => (p i).trans (by omega)
  have t := pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [sq_abs] at t
  have j := street_pair C g a m₀ v e (D.potentialAt u) (dy.trans (by omega))
    ((p n).trans (by omega))
  have y₀ := sq_nonneg (u z-u (D.truePerm^[n] z) + (D.potentialAt u (ψ y) -
    D.potentialAt u (ψ (D.truePerm^[n] z).2)))
  unfold travel
  linarith only [t,j,y₀,street_nn G B k O (D.potentialAt u) z.2,
    sq_nonneg (D.nearby u G (reach B k) z.2)]


end Conduct
end Gap

end PD3
