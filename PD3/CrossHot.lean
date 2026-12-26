module

public import PD3.CrossCenter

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

theorem cross_ray (D : Crossing I X) (a : D.Active)
    (g : RangeOK B N J) (b : Ample B) (h : B^n ≤ N)
    (edges : ∀ i, D.C.edge i ∈ G.edges)
    (L W : List (List I)) (l : ∀ i ∈ L, G.Sweep D.C.edge i) (o : D.C.order = L.flatten)
    (w : ∀ i ∈ W, G.Sweep D.C.edge i) {m : List I} (e : D.C.order = W.flatten ++ m)
    (u : ∀ i, (D.p i).mass true = q) (hq : 0 ≤ q) (v : q ≤ 1/2)
    (hs : L.length*q ≤ s) (hd : 0 < d) (hw : d ≤ W.length*q)
    (r : 4*reach B (B^n) j < N) (y : ball G D.x (2*reach B (B^n) j) ⊆ D.B)
    {z : Coord 3} (line : ray Z z (reach B (B^n) j) ⊆ D.A)
    (ne : D.o ≠ D.y) (os : D.r ∉ D.A) (o₀ : D.x ∉ D.A) (o₁ : D.z ∉ D.P)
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
  have y₁ := D.high_average Z a g b h o₁ ne c d₁ w₁ u₁ k₁
  have y₂ := D.pin_average Z a g b h o₀ os (w₂.trans line) u₂ k₂
  rw [r₁,Nat.cast_pow,Nat.cast_ofNat] at y₁
  rw [r₂,Nat.cast_pow,Nat.cast_ofNat] at y₂
  have K := mul_le_mul_of_nonneg_left k (budget_pos bp n).le
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (by positivity),ceiling]
  linarith only [y₁,y₂,K]

end Gap

namespace Gap

open Canopy Alarm
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  {G : Ground X} {N B J k n j R : ℕ} (Z : Chart 3 N G) {q d s t : ℝ}
  (C : Schedule I X) (p : I → Law Bool)

def Crossing.pay (D : Crossing I X) :=
  ind (D.x ∉ D.A ∧ D.r ∉ D.A ∧ D.z ∉ D.P) * D.h D.z

theorem cross_mobile (D : Crossing I X) (a : D.Active) (ne : D.r ≠ D.x)
    (g : RangeOK B N J) (b : Ample B) (h : B^n ≤ N)
    (edges : ∀ i, D.C.edge i ∈ G.edges)
    (L W : List (List I)) (l : ∀ i ∈ L, G.Sweep D.C.edge i) (o : D.C.order = L.flatten)
    (w : ∀ i ∈ W, G.Sweep D.C.edge i) {m : List I} (e : D.C.order = W.flatten ++ m)
    (u : ∀ i, (D.p i).mass true = q) (hq : 0 ≤ q) (v : q ≤ 1/2)
    (hs : L.length*q ≤ s) (hd : 0 < d) (hw : d ≤ W.length*q)
    (r : 4*reach B (B^n) j < N) (y : ball G D.x (2*reach B (B^n) j) ⊆ D.B)
    {b₀ : Coord 3} (z : ray Z b₀ (reach B (B^n) j) ⊆ D.A) :
    D.pay ≤
      penalty B n j s d + ind (D.x ∉ D.A ∧ ¬Frequent G (reach B (B^n) j)
        (width B (B^n) j) (D.bad Z B J (B^n) W.flatten)) +
        (G.edges.card:ℝ)*q*D.fires D.C.order := by
  have hp : 0 ≤ penalty B n j s d := Real.sqrt_nonneg _
  have hm := mul_nonneg (mul_nonneg (Nat.cast_nonneg G.edges.card) hq) (D.fires_nonneg D.C.order)
  change ind (D.x ∉ D.A ∧ D.r ∉ D.A ∧ D.z ∉ D.P) * D.h D.z ≤ _
  by_cases x : D.x ∉ D.A ∧ D.r ∉ D.A ∧ D.z ∉ D.P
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
  exact cross_ray Z D a g b h edges L W l o w e u hq v hs hd hw r y z (fun h => ne (congrArg Prod.snd h)) x.2.1 x.1 x.2.2 t f

end Gap

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Crossing
open Canopy Alarm

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J j k r R : ℕ} (C : Chart 3 N G) {q : ℝ}


variable (D : Crossing I X)

theorem partial_escape (a : 0 ≤ q) (e : ∀ i, D.C.edge i ∈ G.edges) {x y : X}
    (b : R < G.dist x y) {v : I → Bool} (hv : near G R D.C.edge x v D.w)
    (j : ℕ) :
    1 ≤ grow D.C.edge (extra q v) (trace D.C₀.next D.i₀ j).reverse
      (G.far x R) (D.atStep y j).2 := by
  induction j with
  | zero => simp [Crossing.at_entry,Ground.far,b]
  | succ j ih =>
    let i := D.C₀.next^[j] D.i₀
    have f : trace D.C₀.next D.i₀ (j+1) = trace D.C₀.next D.i₀ j ++ [i] := by
      rw [trace_add]
      simp [trace,i]
    have g : (D.atStep y (j+1)).2 = D.C₀.action (D.setting false) i (D.atStep y j).2 := by
      rw [D.at_next]
      change D.C₀.action (D.setting false) (D.atStep y j).1 _ = _
      rw [D.at_fst]
    rw [f,List.reverse_append,List.reverse_singleton,List.singleton_append,g]
    exact one_back (b := D.setting false i) (e i) (D.w i) (v i)
      (fun h => by
        by_cases r : i ∈ D.bits
        · simpa [Crossing.setting,blend,r] using h
        simp [Crossing.setting,blend,r] at h)
      (hv i) _ (boost_found D.C.edge v a _ _ (fun _ => (ind_mem _).1)) ih a

theorem fast (a : 0 ≤ q) (e : ∀ i, D.C.edge i ∈ G.edges) {x y : X}
    (b : R < G.dist x y) {j : ℕ} (k : j < Fintype.card I) (m : (D.atStep y j).2 = x) :
    rapid G R q D.C D.w x := by
  intro v hv
  have t : trace D.C₀.next D.i₀ (Fintype.card I) = D.C.order := D.C.first_tour
  rw [← Nat.add_sub_of_le k.le,trace_add] at t
  rw [Ground.escape,← t,List.reverse_append,grow.append]
  have y' := partial_escape D a e b hv j
  rw [m] at y'
  exact y'.trans (boost_found _ _ a _ _ (grow.nonneg
    (fun _ => add_nonneg a (ind_mem _).1) _ (fun _ => (ind_mem _).1)) _)

omit [DecidableEq X] [Fintype X] in
theorem warm {l : List I} {x : X} (u : ¬ D.calm l x) : fired D.C l D.w x := by
  unfold Crossing.calm at u
  push Not at u
  obtain ⟨i,hi,r,h⟩ := u
  exact ⟨i,hi,r,by simpa using h⟩

include C in
theorem danger (a : 0 ≤ q) (e : ∀ i, D.C.edge i ∈ G.edges) {l : List I}
    {x : X} (u : ¬ D.secure G R l x) :
    ball G x 16 ⊆ hot G R q D.C l D.w := by
  intro y hy
  rw [hot_iff,hotAt]
  have b := mem_ball.mp hy
  rw [C.symm] at b
  unfold Crossing.secure at u
  rcases not_and_or.mp u with k|k
  · push Not at k
    obtain ⟨z,hz,f⟩ := k
    exact ⟨z,mem_ball.mpr ((C.triangle b hz).trans (by omega)),Or.inr (warm D f)⟩
  push Not at k
  obtain ⟨z,j,w,h,d⟩ := k
  exact ⟨x,mem_ball.mpr (b.trans (by omega)),Or.inl (fast D a e d w h)⟩

def expanded (G : Ground X) (R : ℕ) (q : ℝ) (l : List I) :=
  slice D.i₀ D.read ∪ hot G R q D.C l D.w

theorem walls_sub (l : List I) : D.walls l ⊆ expanded D G R q l := by
  intro x hx
  rcases (mem_filter.mp hx).2 with u|u
  · exact mem_union_left _ ((in_slice ..).mpr u)
  exact mem_union_right _ (hot_iff.mpr
    ⟨x,mem_ball.mpr ((G.self x).trans_le (Nat.zero_le _)),Or.inr (warm D u)⟩)

theorem bad_atom (g : RangeOK B N J) (a : 0 ≤ q) (e : ∀ i, D.C.edge i ∈ G.edges)
    (l : List I) (x : X) (b : D.bad C B J R l x) :
    ∃ k ≤ J, atom C B R k x (expanded D G R q l) := by
  rcases b with u|u
  · obtain ⟨k,hk,h⟩ := obstacle_atom C u
    exact ⟨k,hk,atom_mono C h (walls_sub D _)⟩
  have r := g.atScale (Nat.zero_le _)
  rw [pow_zero,mul_one] at r
  exact ⟨0,Nat.zero_le _,local_atom C (by omega)
    ((danger C D a e u).trans subset_union_right)⟩

end Crossing
end Gap

end PD3
