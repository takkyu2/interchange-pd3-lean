module

public import PD3.DriftIdle
public import PD3.Visit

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


open Alarm
variable (C : Chart 3 N G) {q : ℝ}

def cloud (G : Ground X) (R : ℕ) (q : ℝ) (l : List I) :=
  slice D.i₀ D.unmarked ∪ hot G R q D.C l D.w

theorem cloud_large (G : Ground X) (R : ℕ) (q : ℝ) (l : List I) :
    D.holes l ⊆ D.cloud G R q l := by
  intro x hx
  rcases (mem_filter.mp hx).2 with h|h
  · exact mem_union_left _ (by simpa [slice] using h)
  unfold calm at h
  push Not at h
  obtain ⟨i,hi,d,b⟩ := h
  exact mem_union_right _ (hot_iff.mpr ⟨x,mem_ball.mpr
    ((G.self x).trans_le (Nat.zero_le _)),Or.inr ⟨i,hi,d,Bool.eq_true_of_not_eq_false b⟩⟩)

omit [Fintype X] in
theorem actual_onto (u : I × X) :
    ∃ x : X, ∃ j < Fintype.card I, D.truePerm^[j] (D.i₀,x) = u := by
  obtain ⟨i,z⟩ := u
  obtain ⟨j,hj,b⟩ := D.C₀.reaches D.i₀ i
  obtain ⟨⟨k,x⟩,l⟩ := (D.truePerm.surjective.iterate j) (i,z)
  refine ⟨x,j,hj,?_⟩
  have m := l
  rw [truePerm,D.C.follow] at m
  have eq : k = D.i₀ := (D.C₀.next.injective.iterate j) ((Prod.mk.inj m).1.trans b.symm)
  rw [eq] at l
  exact l

omit [Fintype X] in
theorem backward_escape (a : 0 ≤ q) (e : ∀ i, D.C.edge i ∈ G.edges) {x y : X}
    {v : I → Bool} (hv : near G R D.C.edge x v D.w)
    (j : ℕ) (b : ∃ i ≤ j, R < G.dist x (D.truePerm^[i] (D.i₀,y)).2) :
    1 ≤ grow D.C.edge (extra q v) (trace D.C₀.next D.i₀ j).reverse
      (G.far x R) (D.truePerm^[j] (D.i₀,y)).2 := by
  induction j with
  | zero =>
    obtain ⟨i,hi,w⟩ := b
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simp only [iterate_zero_apply] at w
    simp [Ground.far,w]
  | succ j ih =>
    obtain ⟨k,hk,w⟩ := b
    by_cases h : k ≤ j
    case neg =>
      obtain rfl : k = j+1 := by omega
      have u := boost_found D.C.edge v a (trace D.C₀.next D.i₀ (j+1)).reverse
        (G.far x R) (fun _ => (ind_mem _).1) (D.truePerm^[j+1] (D.i₀,y)).2
      rwa [Ground.far,ind_true w] at u
    specialize ih ⟨k,h,w⟩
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
theorem backward_fast (a : 0 ≤ q) (e : ∀ i, D.C.edge i ∈ G.edges) {x y : X}
    {j : ℕ} (k : j < Fintype.card I)
    (m : (D.truePerm^[j] (D.i₀,y)).2 = x)
    (b : ∃ i ≤ j, R < G.dist x (D.truePerm^[i] (D.i₀,y)).2) :
    rapid G R q D.C D.w x := by
  intro v hv
  have t : trace D.C₀.next D.i₀ (Fintype.card I) = D.C.order := D.C.first_tour
  rw [← Nat.add_sub_of_le k.le,trace_add] at t
  rw [Ground.escape,← t,List.reverse_append,grow.append]
  have y' := backward_escape D a e hv j b
  rw [m] at y'
  exact y'.trans (boost_found _ _ a _ _ (grow.nonneg
    (fun _ => add_nonneg a (ind_mem _).1) _ (fun _ => (ind_mem _).1)) _)


theorem safe_leg (g : RangeOK B N J) (a : 0 ≤ q) (e : ∀ i, D.C.edge i ∈ G.edges)
    {z : I × X} (b : ¬blocked C B J R (D.cloud G R q l) z.2) (t : z ∉ D.unmarked) :
    ∃ y ∉ D.holes l, ∃ k < Fintype.card I,
      D.truePerm^[k] (D.i₀,y) = z ∧
      ∀ i ≤ k, G.dist z.2 (D.truePerm^[i] (D.i₀,y)).2 ≤ R := by
  obtain ⟨y,k,hk,p⟩ := D.actual_onto z
  have u : ¬red C B J R (D.cloud G R q l) z.2 := by
    rintro ⟨i,m,c⟩
    exact b (blocked_of_atom C rfl m c)
  obtain ⟨x,hx,m⟩ := green_site C g u
  have f : ¬hotAt G R q D.C l D.w x := fun c => m (mem_union_right _ (hot_iff.mpr c))
  have r := mem_ball.mp hx
  rw [C.symm] at r
  have d : ∀ i ≤ k, G.dist z.2 (D.truePerm^[i] (D.i₀,y)).2 ≤ R := by
    intro i hi
    by_contra! w
    exact f ⟨z.2,mem_ball.mpr (by omega),Or.inl (D.backward_fast a e hk
      (congrArg Prod.snd p) ⟨i,hi,w⟩)⟩
  refine ⟨y,?_,k,hk,p,d⟩
  have o : (D.i₀,y) ∉ D.unmarked := by rw [← D.same_dead _ k,p]; exact t
  have s : G.dist z.2 y ≤ R := d 0 (Nat.zero_le _)
  have c : D.calm l y := fun i j h => Bool.eq_false_iff.mpr fun w =>
    f ⟨y,mem_ball.mpr ((C.triangle r s).trans (by omega)),Or.inr ⟨i,j,h,w⟩⟩
  exact fun e => ((mem_filter.mp e).2.resolve_left o) c

end Probe
end Gap

end PD3
