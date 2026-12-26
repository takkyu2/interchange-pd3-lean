module

public import PD3.MatchFlatten

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Current Conduct Canopy
set_option synthInstance.maxSize 512
namespace Panel
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H K : ℕ} {x y : X}
  {L p : ℝ} {D : Probe I X} {l m : List I}
  {h : I → Bool} {u : I × X → ℝ} {z : I × X}

def ConstantAt (D : Probe I X) (u : I × X → ℝ) (x : X) :=
  ∀ i, ∀ b : Bool, 0 < (D.p i).mass b → u (branch D b (i,x)) = u (i,x)

theorem ConstantAt.heat (a : ConstantAt D u x) (i : I) :
    D.heatAt u (i,x) = 0 := by
  rw [Probe.heatAt,one_bit D _ (fun y => (u y - u (i,x))^2)]
  exact ((D.p i).congr_on (g := fun _ => 0) (fun b v => by rw [a i b v]; simp)).trans
    (Law.const ..)

theorem ConstantAt.bill (a : ConstantAt D u x) :
    D.bill u x = 0 := sum_eq_zero fun i _ => a.heat i

theorem ConstantAt.flux (a : ConstantAt D u x) (v : Thin D h p) :
    D.flux u x = 0 := by
  refine sum_eq_zero fun i _ => abs_eq_zero.mpr ?_
  have e := v.actual_cost u (i,x)
  rw [a.heat] at e
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right e v.positive) (sq_nonneg _))

theorem free_equal (v : Thin D h p) (o : D.C.order = l ++ m)
    {f : Bond X} (hf : f ∈ G.edges) (a : ConstantAt D u f.x) (b : ConstantAt D u f.y) :
    f.cost (barriers D G l L h) (D.potentialAt u) = 0 := by
  unfold Bond.cost
  split
  next t =>
    obtain ⟨tx,cx,_,mx⟩ := clear_site t.1
    obtain ⟨ty,cy,_,_⟩ := clear_site t.2
    obtain ⟨i,g,rfl,w⟩ := mx f hf (Or.inl rfl)
    have bx : (D.C.edge i).x ∉ D.holes l := by
      simp only [Probe.holes,mem_filter,mem_univ,true_and,not_or,not_not]; exact ⟨tx,cx⟩
    have by' : (D.C.edge i).y ∉ D.holes l := by
      simp only [Probe.holes,mem_filter,mem_univ,true_and,not_or,not_not]; exact ⟨ty,cy⟩
    have d := v.crossing u (D.unlocked o g bx by') w
    have fx := (D.quiet_pair u o g (D.hole_free bx).2).1
    have fy := (D.quiet_pair u o g (D.hole_free by').2).2
    rw [a.flux v] at fx
    rw [b.flux v] at fy
    rw [a.bill,mul_zero] at d
    have ex := sub_eq_zero.mp (abs_nonpos_iff.mp fx)
    have ey := sub_eq_zero.mp (abs_nonpos_iff.mp fy)
    rw [ex,ey] at d
    rw [sub_sq_comm]
    exact le_antisymm d (sq_nonneg _)
  rfl

theorem travel_zero (v : Thin D h p) (o : D.C.order = l ++ m)
    (f : ∀ y, G.dist x y ≤ Conduct.reach B k+1 → ConstantAt D u y) :
    Conduct.travel D G B k (barriers D G l L h) u x = 0 := by
  have a : D.nearby u G (Conduct.reach B k) x = 0 :=
    sum_eq_zero fun y w => (f y ((mem_ball.mp w).trans (Nat.le_succ _))).flux v
  have b : Grid.charge G (barriers D G l L h) (D.potentialAt u) x (Conduct.reach B k) = 0 := by
    refine sum_eq_zero fun e d => ?_
    by_cases q : G.dist x e.x ≤ Conduct.reach B k
    · exact mul_eq_zero_of_right _ (free_equal v o d (f _ (q.trans (Nat.le_succ _)))
        (f _ ((G.step _ e d).2.trans (Nat.succ_le_succ q))))
    exact mul_eq_zero_of_left (ind_false q) _
  simp [Conduct.travel,Conduct.street,a,b]

variable {C : Chart 3 N G} {ψ : X → X} {q : ℝ}

theorem constant_approach (v : Thin D h p) (o : D.C.order = l ++ m)
    (g : RangeOK B N J) (a : Ample B) (m₀ : i+1+r+4 ≤ J)
    (b : 16 ≤ B^r) (hq : 0 ≤ q) (edges : ∀ i, D.C.edge i ∈ G.edges)
    (t : Conduct.accessible C B J i (B^r) (barriers D G l L h)
      (canopy D G l L q (B^r) h) ψ z.2)
    (d : z ∉ D.unmarked) (dy : G.dist z.2 y ≤ 1)
    (hit : ∃ n, visitFree C B J (B^r) (canopy D G l L q (B^r) h) (D.truePerm^[n] z))
    (f : ∀ w, G.dist z.2 w ≤ Conduct.reach B (i+1+r)+1 → ConstantAt D u w) :
    u z = D.potentialAt u (ψ y) := by
  have h := Conduct.approach C D g a m₀ b rfl hq edges t d dy hit u
  rw [travel_zero v o f] at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

end Panel
end Gap.Sync

end PD3
