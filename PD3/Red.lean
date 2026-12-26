module

public import PD3.MarkedCover
public import PD3.FlagStatic

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Alarm

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J j k r R : ℕ} (C : Chart 3 N G) {q : ℝ}


open Canopy

def red (B J R : ℕ) (O : Finset X) (x : X) := ∃ i ≤ J, atom C B R i x O

theorem red_mono {O P : Finset X} {x : X} (h : O ⊆ P) (b : red C B J R O x) :
    red C B J R P x := by
  obtain ⟨i,a,t⟩ := b
  exact ⟨i,a,atom_mono C t h⟩

theorem red_free {O P : Finset X} {x : X} (h : O ⊆ P) (b : ¬red C B J R P x) :
    ¬C.irregular B J R O x :=
  fun t => b (red_mono C h (obstacle_atom C t))

theorem green_site {O : Finset X} {x : X} (g : RangeOK B N J) (b : ¬red C B J R O x) :
    ∃ y ∈ ball G x 16, y ∉ O := by
  by_contra! n
  have r := g.atScale (Nat.zero_le _)
  rw [pow_zero,mul_one] at r
  exact b ⟨0,Nat.zero_le _,local_atom C (by omega) (fun z d => n z d)⟩

theorem red_cost (S : Schedule I X) (p : I → Law Bool) (l : List I)
    (x : X) (F U : Finset X) (m : ℝ) (g : RangeOK B N J) {t : ℝ}
    (h : 2 ≤ t) (hj : j ≤ J) (k : width B (B^r) j ≤ R)
    (e : ∀ i, S.edge i ∈ G.edges)
    (price : priceFactor B * ((B^r:ℕ):ℝ)^3 * ((1/t)^90)^6 ≤ 1/2)
    (small : ∀ T, Sparse G B 2 T →
      (rateLaw X p m).prob (fun o => x ∉ F ∪ o.1 ∧ T ⊆ obstacles S F U x o) ≤
        (2*(1/t^104))^(T.card-1))
    (hot' : ∀ y, (joint p).prob (fun w => y ∈ hot G (B^r) q S l w) ≤
      ((1/t)^1000)^(6*2^(r+1))) :
    (rateLaw X p m).prob (fun o => x ∉ F ∪ o.1 ∧
      ¬Frequent G R (width B (B^r) j)
        (red C B J (B^r) (obstacles S F U x o ∪ hot G (B^r) q S l o.2))) ≤
      failureCost X J j (t^103) := by
  let good (o : SampleSpace I X) := x ∉ F ∪ o.1
  let H (o : SampleSpace I X) := hot G (B^r) q S l o.2
  have tp : 0 < t := by linarith
  have u (T) (hT : Sparse G B 2 T) :
      (rateLaw X p m).prob (fun o => T ⊆ H o) ≤ ((1/t)^1000)^T.card := by
    rw [Law.prob,rateLaw,Law.pair_E]
    simp only [H,Law.const]
    exact hot_sparse C p g.base e (by positivity)
      (pow_le_one₀ (by positivity) ((div_le_one tp).mpr (by linarith))) hot' hT
  have a := joint_price (rateLaw X p m) good (obstacles S F U x) H h small u
  have bp : 0 < B := by linarith [g.base]
  refine outer_risk C _ _ _ g (pow_pos bp r) hj k (by positivity) (by positivity) price a _ ?_
  exact fun _ _ _ b => b

variable (D : Probe I X)
omit [Fintype X] in
theorem actual_escape (a : 0 ≤ q) (e : ∀ i, D.C.edge i ∈ G.edges) {x y : X}
    (b : R < G.dist x y) {v : I → Bool} (hv : near G R D.C.edge x v D.w)
    (j : ℕ) :
    1 ≤ grow D.C.edge (extra q v) (trace D.C₀.next D.i₀ j).reverse
      (G.far x R) (D.truePerm^[j] (D.i₀,y)).2 := by
  induction j with
  | zero => simp [Ground.far,b]
  | succ j ih =>
    let i := D.C₀.next^[j] D.i₀
    have f : trace D.C₀.next D.i₀ (j+1) = trace D.C₀.next D.i₀ j ++ [i] := by
      rw [trace_add]
      simp [trace,i]
    have g : (D.truePerm^[j+1] (D.i₀,y)).2 =
        D.C₀.action D.w i (D.truePerm^[j] (D.i₀,y)).2 := by
      rw [iterate_succ_apply']
      change D.C₀.action D.w (D.truePerm^[j] (D.i₀,y)).1 _ = _
      have z : (D.truePerm^[j] (D.i₀,y)).1 = i := by rw [Probe.truePerm,D.C.follow]
      rw [z]
    rw [f,List.reverse_append,List.reverse_singleton,List.singleton_append,g]
    exact one_back (b := D.w i) (e i) (D.w i) (v i) id
      (hv i) _ (boost_found D.C.edge v a _ _ (fun _ => (ind_mem _).1)) ih a

omit [Fintype X] in
theorem actual_fast (a : 0 ≤ q) (e : ∀ i, D.C.edge i ∈ G.edges) {x y : X}
    (b : R < G.dist x y) {j : ℕ} (k : j < Fintype.card I)
    (m : (D.truePerm^[j] (D.i₀,y)).2 = x) :
    rapid G R q D.C D.w x := by
  intro v hv
  have t : trace D.C₀.next D.i₀ (Fintype.card I) = D.C.order := D.C.first_tour
  rw [← Nat.add_sub_of_le k.le,trace_add] at t
  rw [Ground.escape,← t,List.reverse_append,grow.append]
  have y' := actual_escape D a e b hv j
  rw [m] at y'
  exact y'.trans (boost_found _ _ a _ _ (grow.nonneg
    (fun _ => add_nonneg a (ind_mem _).1) _ (fun _ => (ind_mem _).1)) _)

theorem safe_path (g : RangeOK B N J) (a : 0 ≤ q) (e : ∀ i, D.C.edge i ∈ G.edges)
    {x y : X} {l : List I} {j : ℕ} (k : j < Fintype.card I)
    (m : (D.truePerm^[j] (D.i₀,y)).2 = x)
    (b : ¬red C B J R (expanded D G R q l) x) :
    G.dist x y ≤ R ∧ D.calm l y := by
  obtain ⟨z,hz,n⟩ := green_site C g b
  have u : ¬hotAt G R q D.C l D.w z := fun h => n (mem_union_right _ (hot_iff.mpr h))
  have t := mem_ball.mp hz
  rw [C.symm] at t
  have d : G.dist x y ≤ R := by
    by_contra! r
    exact u ⟨x,mem_ball.mpr (by omega),Or.inl (actual_fast D a e r k m)⟩
  exact ⟨d,fun i f h => Bool.eq_false_iff.mpr fun y' =>
    u ⟨y,mem_ball.mpr ((C.triangle t d).trans (by omega)),Or.inr ⟨i,f,h,y'⟩⟩⟩

end Alarm
end Gap

end PD3
