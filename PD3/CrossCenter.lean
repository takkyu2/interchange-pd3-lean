module

public import PD3.CrossGrid

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Crossing

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Crossing I X)


open Relation

def uphill := Current.highStep D.net D.p D.cut D.h (D.h D.z)
def via := ReflTransGen D.uphill
def high := univ.filter fun x =>
  ∃ u, D.via D.z u ∧ D.via u D.y ∧ u ≠ D.y ∧ u.2 = x

theorem tip_fresh (t : D.z ∉ D.P) (d : D.o ≠ D.y) : D.z ∉ D.read :=
  Current.pair_free (show D.P ⊆ D.Q from subset_union_left) D.source D.target d t

theorem terminal (u : I × X) (p : D.via D.y u) : u = D.y := by
  induction p with
  | refl => rfl
  | tail _ g ih =>
    have b : D.y ∈ D.cut := mem_union_left _ (D.target)
    exact False.elim (g.1 (ih.symm ▸ b))

theorem via_fresh (t : D.z ∉ D.P) (d : D.o ≠ D.y) {u : I × X} (g : D.via D.z u)
    (n : u ∉ D.cut) : u ∉ D.read := by
  induction g with
  | refl => exact D.tip_fresh t d
  | @tail v u _ e ih =>
    obtain ⟨s,_,w,_,rfl⟩ := e
    exact fun b => ih s (D.bypass w b (fun h => n (mem_union_left _ h)))

theorem high_nonempty (t : D.z ∉ D.P) (a : D.Active) (f : 0 < D.h D.z) :
    D.high.Nonempty := by
  have e : D.via D.z D.y := Current.hit_path (D.grounded a) f le_rfl
  have n : D.z ≠ D.y := by
    intro h
    apply t
    rw [h]
    exact D.target
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,D.z,ReflTransGen.refl,e,n,rfl⟩⟩

theorem high_value (t : D.z ∉ D.P) (d : D.o ≠ D.y) {x : X} (b : x ∈ D.high) :
    ∃ i, (i,x) ∉ D.read ∧ D.h D.z ≤ D.h (i,x) := by
  obtain ⟨_,⟨i,y⟩,m,h,n,rfl⟩ := mem_filter.mp b
  have k : (i,y) ∉ D.cut := by
    rcases ReflTransGen.cases_head h with r|⟨_,p,_⟩
    · exact (n r).elim
    exact p.1
  refine ⟨i,D.via_fresh t d m k,?_⟩
  rcases ReflTransGen.cases_tail m with q|⟨_,_,q⟩
  · exact (congrArg D.h q).ge
  exact q.2.1

theorem up_step {G : Ground X} (e : ∀ i, D.C₀.edge i ∈ G.edges)
    (u v : I × X) (h : D.uphill u v) (x : X) :
    G.dist x u.2 ≤ G.dist x v.2 + 1 ∧ G.dist x v.2 ≤ G.dist x u.2 + 1 := by
  obtain ⟨_,_,w,_,rfl⟩ := h
  obtain ⟨i,y⟩ := u
  let r := blend D.bits D.w w
  change G.dist x y ≤ G.dist x (D.C₀.action r i y) + 1 ∧
    G.dist x (D.C₀.action r i y) ≤ G.dist x y + 1
  by_cases b : (D.C₀.edge i).Touch y
  · rcases b with rfl|rfl <;> cases d : r i
    · simp [Circuit.action,d]
    · simpa [Circuit.action,d] using G.step x _ (e i)
    · simp [Circuit.action,d]
    · simpa [Circuit.action,d,and_comm] using G.step x _ (e i)
  have t : D.C₀.action r i y = y := congrArg Prod.snd (D.C₀.fixed r i y b)
  simp [t]

theorem high_spans {G : Ground X} {N : ℕ} (C : Chart 3 N G)
    (e : ∀ i, D.C₀.edge i ∈ G.edges) {r : ℕ}
    (b : ball G D.x (2*r) ⊆ D.B) (t : D.z ∉ D.P) :
    Spans G r D.high := by
  have d : 2*r < G.dist D.z.2 D.y.2 := by
    rw [C.symm]
    exact not_le.mp (fun h => (D.far_tip t).2 (b (mem_ball.mpr h)))
  exact span_path C Prod.snd (D.up_step e) (D.terminal) d D.high
    (by intro x; simp [high,via])

theorem external_zero (a : D.Active) {u : X} (s : u ∈ D.A) (n : D.x ∉ D.A) (m : D.r ∉ D.A) :
    (D.i₀,u) ∉ D.read ∧ D.h₀ u = 0 := by
  have b : (D.i₀,u) ∈ D.P := (in_face ..).mpr ⟨rfl,mem_insert_of_mem (mem_insert_of_mem s)⟩
  have t : (D.i₀,u) ≠ D.y := fun e => n ((Prod.mk.inj e).2 ▸ s)
  refine ⟨fun g => ?_,(Current.hit_pin (D.grounded a) _ (mem_union_left _ b)).trans (ind_false t)⟩
  rcases mem_union.mp g with l|l
  · have k := Current.read_pin (show D.P ⊆ D.Q from subset_union_left) l b
    exact m ((Prod.mk.inj k).2 ▸ s)
  exact t (Current.read_pin (Subset.refl _) l b)

end Crossing
end Gap

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Crossing

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Crossing I X)


variable {G : Ground X} {N B J n j H r : ℕ} (C : Chart 3 N G)

/-- Local conditions checked in addition to the spatial chart. No
independence of the exposed decisions is claimed. -/
def secure (G : Ground X) (R : ℕ) (l : List I) (x : X) :=
  (∀ y, G.dist x y ≤ R → D.calm l y) ∧
  (∀ y j, j < Fintype.card I → (D.atStep y j).2 = x → G.dist x y ≤ R)

def bad (C : Chart 3 N G) (B J R : ℕ) (l : List I) (x : X) :=
  C.irregular B J R (D.walls l) x ∨ ¬D.secure G R l x

theorem unblocked {x y : X} {l : List I}
    (s : D.secure G (B^n) l x) (e : G.dist x y ≤ B^n) (g : (D.i₀,y) ∉ D.read) :
    y ∉ D.walls l := by
  simp [walls,g,s.1 _ e]

theorem sq_osc {l : List I} {x y : X} (g : RangeOK B N J) (b : Ample B)
    (h : B^n ≤ N) (k : ¬ D.bad C B J (B^n) l x) (d : G.dist x y ≤ B^n)
    (t : (D.i₀,y) ∉ D.read) :
    (D.h₀ y - C.value B (D.walls l) D.h₀ J 0)^2 ≤
      osc G B J (B^n) (D.walls l) D.h₀ x ^ 2 := by
  have f := not_or.mp k
  have w := C.terminal D.h₀ g b le_rfl (by decide) h f.1 y
    (D.unblocked (not_not.mp f.2) d t) d
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) w 2

theorem pin_average (a : D.Active) {l : List I} {U : Finset X} (g : RangeOK B N J)
    (b : Ample B) (h : B^n ≤ N) (e : D.x ∉ D.A) (o : D.r ∉ D.A) (v : U ⊆ D.A)
    (s : Sparse G B 8 U) (f : ∀ x ∈ U, ¬D.bad C B J (B^n) l x) :
    U.card * C.value B (D.walls l) D.h₀ J 0 ^ 2 ≤
      budget B n * G.energy (D.walls l) D.h₀ := by
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (C.osc_sum g.base _ _ s J n)
  apply sum_le_sum
  intro x hx
  obtain ⟨u,w⟩ := D.external_zero a (v hx) e o
  have z := D.sq_osc C g b h (f _ hx) ((G.self x).trans_le (Nat.zero_le _)) u
  simpa [w] using z

theorem high_average (a : D.Active) {l : List I} {U : Finset X} (g : RangeOK B N J)
    (b : Ample B) (h : B^n ≤ N) (t : D.z ∉ D.P) (d : D.o ≠ D.y) {K : ℝ} (c : D.Controlled K)
    (p : Packed G (2*B^n) U) (v : U ⊆ D.high) (s : Sparse G B 8 U)
    (f : ∀ x ∈ U, ¬D.bad C B J (B^n) l x) :
    U.card * (D.h D.z)^2 ≤
      6*K + 3*(budget B n * G.energy (D.walls l) D.h₀) +
      3*U.card * C.value B (D.walls l) D.h₀ J 0 ^ 2 := by
  let m := C.value B (D.walls l) D.h₀ J 0
  let u := osc G B J (B^n) (D.walls l) D.h₀
  have l₀ (x) (hx : x ∈ U) : ∃ y, G.dist x y ≤ B^n ∧
      D.h D.z ^ 2 ≤ 3*K*D.charge y + 3*u x ^ 2 + 3*m^2 := by
    obtain ⟨i,e,r⟩ := D.high_value t d (v hx)
    obtain ⟨y,k,d,eq⟩ := D.track_onto (i,x)
    have z := c.2 y k d.le
    rw [eq] at z
    have w := (not_not.mp (not_or.mp (f x hx)).2).2 y k d (congrArg Prod.snd eq)
    have o : (D.h₀ y - m)^2 ≤ u x ^ 2 :=
      D.sq_osc C g b h (f x hx) w (D.track_start t d (by rw [eq]; exact e))
    refine ⟨y,w,(pow_le_pow_left₀ (D.h_unit a _).1 r 2).trans ?_⟩
    have l := three_sq (D.h (i,x)) 0 (D.h₀ y) m
    linarith only [l,z,o]
  let _ : Nonempty X := ⟨D.x⟩
  choose! y d k using l₀
  have t' : Set.InjOn y ↑U := by
    intro x hx z hz e
    by_contra n
    have a' := d z hz
    rw [← e,C.symm] at a'
    have u := C.triangle (d x hx) a'
    have r := p _ hx _ hz n
    omega
  have cl : ∑ x ∈ U, D.charge (y x) ≤ 2 := by
    rw [← sum_image t']
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      D.charge_nonneg i)).trans (D.charges a)
  have z := sum_le_sum k
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at z
  have zz : ∑ x ∈ U, (u x)^2 ≤ _ := C.osc_sum g.base (D.walls l) D.h₀ s J n
  unfold m at z
  linarith only [z,zz,mul_le_mul_of_nonneg_left cl c.1]

include C in
theorem select_centers (g : RangeOK B N J) {l : List I} (s : B^j ≤ H) (e : B^n ≤ H)
    (r₀ : 10*H*2^j ≤ r) (f : Frequent G r H (D.bad C B J (B^n) l)) {T : Finset X}
    (h : Spans G r T) (t : T.Nonempty) :
    ∃ U ⊆ T, U.card = 2^j ∧ Packed G (2*B^n) U ∧ Sparse G B 8 U ∧
    ∀ x ∈ U, ¬D.bad C B J (B^n) l x := by
  have bp : 0 < B := by linarith [g.base]
  obtain ⟨U,v,w,d,k⟩ := extract C f h t r₀ ((pow_pos bp j).trans_le s)
  have a : Packed G (2*B^j) U := fun x hx y hy u => lt_of_le_of_lt (by omega) (d x hx y hy u)
  exact ⟨U,v,w,fun x hx y hy u => lt_of_le_of_lt (by omega) (d x hx y hy u),
    packed_sparse C a bp w.le,k⟩

end Crossing
end Gap

end PD3
