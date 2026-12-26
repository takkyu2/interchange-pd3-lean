module

public import PD3.FamilyCost
public import PD3.DenseTrace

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


variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (u : I × X → ℝ) {z : I × X}

variable {t : ℕ}

variable {Y : Finset (I × X)} {f : I → ℝ}

include a in
theorem clear_port {x y : X} (b : G.dist x y ≤ H) :
    port C B J R H ∅ x y := by
  refine ⟨notMem_empty _,y,b,?_,by simp [G.self]⟩
  rintro ⟨i,m,_,_,T,t,h⟩
  have d := (Chart.witness_shape a.scales m t).2.1
  have g := card_le_card h
  rw [d,card_empty] at g
  exact (show 0 < 6*2^i by positivity).not_ge g

def district (G : Ground X) (B j R r : ℕ) (φ : X → ℝ) (x : X) :=
  16*pathFactor B^2*Grid.charge G ∅ φ x (radius B j (2*r) R)

omit [Fintype X] in
theorem district_nn (G : Ground X) (B j R r : ℕ) (φ : X → ℝ) (x : X) :
    0 ≤ district G B j R r φ x := mul_nonneg (by positivity) (Grid.charge_nonneg ..)

theorem district_total (C : Chart 3 N G) (B j R r : ℕ) (φ : X → ℝ) :
    ∑ x, district G B j R r φ x ≤ localLoss B j (2*r) R * G.energy ∅ φ := by
  unfold district localLoss
  rw [← mul_sum,mul_assoc (16*pathFactor B^2)]
  exact mul_le_mul_of_nonneg_left (sum_local C ..) (by positivity)

include a in
theorem district_sq (φ : X → ℝ) {x y w : X} (b : G.dist x y ≤ 2*(2*r))
    (d : G.dist x w ≤ 2*(2*r)) :
    (φ y - φ w)^2 ≤ district G B j R r φ x := by
  have t := a.fits
  have o := a.inner
  exact compare_ports C φ a.scales a.ample a.lev (by omega) o
    (a.clear_port b) (a.clear_port d)

include a v in
theorem zero_local (b : D.Sectioned G N f) (c : Closed D.truePerm Y)
    (z : I × X) (close : ∀ w ∈ Y, G.dist z.2 w.2 ≤ 2*r) :
    totalFlow D.C₀.wiring (GateCharge.spatial D.C₀ f) Y D.w = 0 := by
  have d : 16 * (2*r+1) < N := by
    have := a.scales.atScale a.lev
    have := a.fits
    have := a.inner
    omega
  obtain ⟨u,e⟩ := b.local_form C z.2 d
  have eq (w : I × X) (k : w ∈ Y) :
      row D.C₀.wiring (GateCharge.spatial D.C₀ f) D.w w =
        u (D.truePerm w).2 - u w.2 := by
    obtain ⟨i,x⟩ := w
    have m : G.dist z.2 x ≤ 2*r := close (i,x) k
    change GateCharge.spatial D.C₀ f (i,x) (D.truePerm (i,x)) =
      u (D.truePerm (i,x)).2 - u x
    by_cases o : (D.C.edge i).Touch x
    · have j := G.step z.2 _ (v.edges i)
      have g := e i (by rcases o with rfl | rfl <;> omega)
      rcases o with rfl | rfl <;> cases q : D.w i <;>
        simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed,truePerm,Circuit.action,
          q,show D.C₀.edge i = D.C.edge i from rfl,(D.C.edge i).ne,(D.C.edge i).ne.symm,g]
    rw [truePerm,D.C₀.fixed _ _ _ o]
    simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed]
  unfold totalFlow
  rw [sum_congr rfl eq,sum_sub_distrib,c.sum (fun w => u w.2),sub_self]


theorem inside_zero (C : Chart 3 N G) (c : Closed D.truePerm Y) {y : I × X}
    (close : ∀ w ∈ Y, G.dist y.2 w.2 ≤ 2*r)
    (p : ∀ t ∈ D.cut, u t = 0) (w : z ∈ Y) (e : z ∉ D.unmarked) :
    u z ^ 2 ≤ D.expense G B j R r l u z.2 := by
  have b (n : ℕ) : D.truePerm^[n] z ∈ Y := by
    induction n with
    | zero => exact w
    | succ n ih => rw [iterate_succ_apply',c]; exact ih
  obtain ⟨m,t⟩ := (not_not.mp (mt mem_dead.mpr e) : Live D.truePerm D.P z)
  have g : D.truePerm^[m+1] z ∈ D.P := by rwa [iterate_succ_apply]
  have f := D.local_path u (G := G) (x := z.2) (z := z) (r := 4*r) (n := m+1)
    fun i _ => (C.triangle ((C.symm ..).trans_le (close z w)) (close _ (b i))).trans (by omega)
  rw [p _ (mem_union_left _ g),zero_sub,abs_neg] at f
  have k := pow_le_pow_left₀ (abs_nonneg _) f 2
  rw [sq_abs] at k
  unfold expense
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (Grid.charge_nonneg ..))
  exact k.trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))

theorem escaped {S : Type} [DecidableEq S] [Fintype S] {π : Equiv.Perm S} {T : Finset S}
    (c : Cycle π T) {x y : S} (p : x ∈ T) (q : y ∈ T) :
    ∃ n : ℕ, π^[n] x = y := by
  by_contra d
  have k : x ∈ dead π {y} := by
    refine mem_dead.mpr ?_
    rintro ⟨n,v⟩
    exact d ⟨n+1,mem_singleton.mp v⟩
  exact disjoint_left.mp (dead_disjoint π {y}) (mem_singleton_self y)
    (c.le_of_mem (closed_dead _ _) p k q)

end Layout
end Probe
end Gap

end PD3
