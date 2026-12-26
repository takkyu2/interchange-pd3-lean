module

public import PD3.PortTravel
public import PD3.OffSquare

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

open Probe.Layout
variable {Y : Finset (I × X)} {f : I → ℝ} {η : X → ℕ}

include C in
theorem zero_turn (edges : ∀ i, D.C.edge i ∈ G.edges) (b : D.Sectioned G N f)
    (c : Closed D.truePerm Y) (z : I × X) (short : 16 * (L+1) < N)
    (close : ∀ w ∈ Y, G.dist z.2 w.2 ≤ L) :
    ∑ w ∈ Y, stepCharge D f w = 0 := by
  obtain ⟨u,e⟩ := b.local_form C z.2 short
  have eq (w : I × X) (k : w ∈ Y) :
      row D.C₀.wiring (GateCharge.spatial D.C₀ f) D.w w =
        u (D.truePerm w).2 - u w.2 := by
    obtain ⟨i,x⟩ := w
    have m : G.dist z.2 x ≤ L := close (i,x) k
    change GateCharge.spatial D.C₀ f (i,x) (D.truePerm (i,x)) =
      u (D.truePerm (i,x)).2 - u x
    by_cases o : (D.C.edge i).Touch x
    · have j := G.step z.2 _ (edges i)
      have g := e i (by rcases o with rfl | rfl <;> omega)
      rcases o with rfl | rfl <;> cases q : D.w i <;>
        simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed,Probe.truePerm,Circuit.action,
          q,show D.C₀.edge i = D.C.edge i from rfl,(D.C.edge i).ne,(D.C.edge i).ne.symm,g]
    rw [Probe.truePerm,D.C₀.fixed _ _ _ o]
    simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed]
  unfold stepCharge
  rw [sum_congr rfl eq,sum_sub_distrib,c.sum (fun w => u w.2),sub_self]

def routes (B J j r : ℕ) (l : List I) (K q : ℝ) (h : I → Bool)
    (ψ : X → X) (η : X → ℕ) :=
  ∀ x, η x ≤ j ∧
    accessible C B J (η x) (B^r) (barriers D G l K h) (canopy D G l K q (B^r) h) ψ x ∧
    ∀ A : ℝ, 1 ≤ A → A^(η x) ≤ tax C B j (B^r) (canopy D G l K q (B^r) h) x A

def localTravel (G : Ground X) (B r : ℕ) (l : List I) (K : ℝ)
    (h : I → Bool) (η : X → ℕ) (u : I × X → ℝ) (x : X) :=
  travel D G B (η x+1+r) (barriers D G l K h) u x

theorem loop_correction (g : RangeOK B N J) (a : Ample B) (m₀ : j+1+r+4 ≤ J)
    (b : 16 ≤ B^r) (hq : 0 ≤ q) (edges : ∀ i, D.C.edge i ∈ G.edges)
    (v : routes C D B J j r l K q h ψ η)
    (sec : D.Sectioned G N f) (u : I × X → ℝ)
    (c : Cycle D.truePerm Y) (live : ∀ z ∈ Y, z ∉ D.unmarked) :
    ∃ p : ℝ, (∑ z ∈ Y, stepCharge D f z) * p = 0 ∧
      ∀ z ∈ Y, ∀ y, G.dist z.2 y ≤ 1 →
        (u z - D.potentialAt u (ψ y) - p)^2 ≤ localTravel D G B r l K h η u z.2 := by
  let W := canopy D G l K q (B^r) h
  have room (x) : η x + 1+r+4 ≤ J := by have := (v x).1; omega
  by_cases hit : ∃ w ∈ Y, visitFree C B J (B^r) W w
  · obtain ⟨w,hw,t⟩ := hit
    refine ⟨0,mul_zero _,fun z hz y dy => ?_⟩
    rw [sub_zero]
    obtain ⟨n,e⟩ := Probe.Layout.escaped c hz hw
    exact approach C D g a (room _) b rfl hq edges (v z.2).2.1 (live z hz) dy
      ⟨n,by rwa [e]⟩ u
  obtain ⟨w,hw⟩ := c.2.1
  have lost (z) (hz : z ∈ Y) : ¬∃ t, visitFree C B J (B^r) W (D.truePerm^[t] z) := by
    rintro ⟨n,k⟩
    apply hit
    refine ⟨_,?_,k⟩
    clear k
    induction n with
    | zero => exact hz
    | succ n ih => rw [iterate_succ_apply',c.1]; exact ih
  refine ⟨u w - D.potentialAt u (ψ w.2),mul_eq_zero_of_left ?_ _,fun z hz y dy =>
    inside C D g a (room _) b rfl edges (v z.2).2.1 dy (lost z hz) (Probe.Layout.escaped c hz hw) u⟩
  apply zero_turn C D edges sec c.1 w (L := 2*width B (B^r) (η w.2)+1)
  · have p := g.atScale (room w.2)
    have t := scale_fit g.base (η w.2+1+r)
    rw [ray_scale] at t
    have := grow_width g.base (B^r) (η w.2)
    omega
  intro z hz
  obtain ⟨n,rfl⟩ := Probe.Layout.escaped c hw hz
  exact trapped C D edges (v w.2).2.1 (lost w hw) n


theorem fired_here {f : I → ℝ} (m : stepCharge D f z ≠ 0) : z ∈ D.slit D.w univ := by
  obtain ⟨i,x⟩ := z
  refine (D.in_slit ..).mpr ⟨mem_univ _,?_⟩
  change GateCharge.spatial D.C₀ f (i,x) (D.C₀.perm D.w (i,x)) ≠ 0 at m
  by_cases t : (D.C.edge i).Touch x
  · refine ⟨t,?_⟩
    by_contra a
    exact m (by simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed,
      Circuit.action,Bool.eq_false_iff.mpr a])
  rw [D.C₀.fixed _ _ _ t] at m
  exact False.elim (m (by simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed]))

open Real

theorem circuit_bound (g : RangeOK B N J) (a : Ample B) (m₀ : j+1+r+4 ≤ J)
    (b : 16 ≤ B^r) (hq : 0 ≤ q) (edges : ∀ i, D.C.edge i ∈ G.edges)
    (v : routes C D B J j r l K q h ψ η)
    (sec : D.Sectioned G N f) (u : I × X → ℝ)
    (c : Cycle D.truePerm Y) (live : ∀ z ∈ Y, z ∉ D.unmarked) :
    |∑ z ∈ Y, stepCharge D f z * D.offset ψ u z| ≤
      ∑ z ∈ Y, if z ∈ D.slit D.w univ then √(localTravel D G B r l K h η u z.2) else 0 := by
  obtain ⟨p,w,t⟩ := loop_correction C D g a m₀ b hq edges v sec u c live
  have e : (∑ z ∈ Y, stepCharge D f z * D.offset ψ u z) =
      ∑ z ∈ Y, stepCharge D f z * (D.offset ψ u z - p) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,w,sub_zero]
  rw [e]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z hz => ?_)
  by_cases w : stepCharge D f z = 0
  · rw [w,zero_mul,abs_zero]
    split <;> positivity
  have j₁ := fired_here D w
  have tt := ((D.in_slit ..).mp j₁).2.1
  have d : G.dist z.2 (D.C.edge z.1).x ≤ 1 := by
    have m := G.step z.2 _ (edges z.1)
    rcases tt with d|d <;> rw [d] at m ⊢ <;> simp only [G.self] at * <;> omega
  rw [ite_eq_left j₁,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (step_le D sec.1 z)).trans
    (le_sqrt_of_sq_le (by rw [sq_abs]; exact t z hz _ d))


end Conduct
end Gap

end PD3
