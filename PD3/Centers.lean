module

public import PD3.HighSites

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers
open Toth34.Route Toth34.Grid
namespace Gap
namespace Probe

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X)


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
    (b : Ample B) (h : B^n ≤ N) (e : D.x ∉ D.A) (v : U ⊆ D.A)
    (s : Sparse G B 8 U) (f : ∀ x ∈ U, ¬D.bad C B J (B^n) l x) :
    U.card * C.value B (D.walls l) D.h₀ J 0 ^ 2 ≤
      budget B n * G.energy (D.walls l) D.h₀ := by
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (C.osc_sum g.base _ _ s J n)
  apply sum_le_sum
  intro x hx
  obtain ⟨u,w⟩ := D.external_zero a (v hx) e
  have z := D.sq_osc C g b h (f _ hx) ((G.self x).trans_le (Nat.zero_le _)) u
  simpa [w] using z

theorem high_average (a : D.Active) {l : List I} {U : Finset X} (g : RangeOK B N J)
    (b : Ample B) (h : B^n ≤ N) (t : D.z ∉ D.P) {K : ℝ} (c : D.Controlled K)
    (p : Packed G (2*B^n) U) (v : U ⊆ D.high) (s : Sparse G B 8 U)
    (f : ∀ x ∈ U, ¬D.bad C B J (B^n) l x) :
    U.card * (D.h D.z)^2 ≤
      6*K + 3*(budget B n * G.energy (D.walls l) D.h₀) +
      3*U.card * C.value B (D.walls l) D.h₀ J 0 ^ 2 := by
  let m := C.value B (D.walls l) D.h₀ J 0
  let u := osc G B J (B^n) (D.walls l) D.h₀
  have l₀ (x) (hx : x ∈ U) : ∃ y, G.dist x y ≤ B^n ∧
      D.h D.z ^ 2 ≤ 3*K*D.charge y + 3*u x ^ 2 + 3*m^2 := by
    obtain ⟨i,e,r⟩ := D.high_value t (v hx)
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

theorem return_energy (a : D.Active) {l : List I} (g : RangeOK B N J) (b : Ample B)
    (h : B^n ≤ N) (s : B^j ≤ H) (e : B^n ≤ H) (r₀ : 10*H*2^j ≤ r) (r₁ : 4*r < N)
    (edges : ∀ i, D.C₀.edge i ∈ G.edges) (far' : ball G D.x (2*r) ⊆ D.B)
    (line : diagonal C r ⊆ D.A) (o : D.x ∉ D.A) (t : D.z ∉ D.P) {K : ℝ} (c : D.Controlled K)
    (f : Frequent G r H (D.bad C B J (B^n) l)) :
    (2:ℝ)^j * (D.h D.z)^2 ≤ 6*K + 6*(budget B n * G.energy (D.walls l) D.h₀) := by
  rcases (D.h_unit a D.z).1.eq_or_lt with r|r
  · rw [← r,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact add_nonneg (mul_nonneg (by norm_num) c.1) (mul_nonneg (by norm_num)
      (mul_nonneg (budget_pos (show 0 < B by linarith [g.base]) _).le (G.nonneg _ _)))
  obtain ⟨U,v,w,d,u,k⟩ := D.select_centers C g s e r₀ f
    (D.high_spans C edges far' t) (D.high_nonempty t a r)
  obtain ⟨V,z,p,_,q,i⟩ := D.select_centers C g s e r₀ f
    (diagonal_spans C r₁) (diagonal_nonempty C _)
  have h₁ := D.high_average C a g b h t c d v u k
  have h₂ := D.pin_average C a g b h o (z.trans line) q i
  rw [w,Nat.cast_pow,Nat.cast_ofNat] at h₁
  rw [p,Nat.cast_pow,Nat.cast_ofNat] at h₂
  linarith only [h₁,h₂]

end Probe
end Gap

end PD3
