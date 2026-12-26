module

public import PD3.CrossLocal

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Crossing

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Crossing I X)


def Controlled (K : ℝ) := 0 ≤ K ∧ ∀ x j, j ≤ Fintype.card I →
    (D.h (D.atStep x j) - D.h₀ x)^2 ≤ K * D.charge x

theorem control (a : D.Active) {G : Ground X} (L : List (List I))
    (g : ∀ l ∈ L, G.Sweep D.C₀.edge l) (o : D.C.order = L.flatten)
    {q : ℝ} (hq : 0 ≤ q) (u : q ≤ 1/2) (r : ∀ i, (D.p i).mass true = q)
    {s : ℝ} (b : L.length*q ≤ s) (m : (G.edges.card:ℝ)*q*D.fires D.C.order ≤ 1) :
    D.Controlled (4+16*s) :=
  ⟨by have := (mul_nonneg (Nat.cast_nonneg _) hq).trans b; positivity,
    fun x => D.track_price a hq u r x (D.price_bound L g o x hq b m)⟩

def ends (e : Bond X) := D.charge e.x + D.charge e.y

def edgeCharge (i : I) := D.e (i,(D.C₀.edge i).x)

theorem three_sq (x y z t : ℝ) : (x-y)^2 ≤
    3*((z-x)^2 + (t-y)^2) + 3*(t-z)^2 := by
  nlinarith only [sq_nonneg (x-z-(z-t)),sq_nonneg (z-t-(t-y)),sq_nonneg (t-y-(x-z))]

theorem compare_edge {K : ℝ} (h : D.Controlled K) {l m : List I}
    (a : D.C.order = l ++ m) {q : ℝ} (hq : 0 ≤ q)
    (r : ∀ i, (D.p i).mass true = q) (u : q ≤ 1/2) (i : I) (g : i ∈ l) :
    q * (D.C₀.edge i).cost (D.walls l) D.h₀ ≤
      3*q*K*D.ends (D.C₀.edge i) + 3*D.edgeCharge i := by
  rw [Bond.cost]
  let x := (D.C₀.edge i).x
  let y := (D.C₀.edge i).y
  split
  next z =>
    obtain ⟨j,b,e,_⟩ := (D.calm_rows a g z.1).2
    obtain ⟨k,c,_,f⟩ := (D.calm_rows a g z.2).2
    have d := h.2 x j b.le
    have t := h.2 y (k+1) c
    change D.atStep x j = _ at e
    change D.atStep y (k+1) = _ at f
    rw [e] at d
    rw [f] at t
    have v := D.cross_price a g z.1 z.2 r u
    have w := three_sq (D.h₀ x) (D.h₀ y) (D.h (i,x)) (D.h (D.C₀.next i,y))
    unfold ends edgeCharge
    unfold x y at *
    linarith only [mul_le_mul_of_nonneg_left w hq, mul_le_mul_of_nonneg_left d hq,
      mul_le_mul_of_nonneg_left t hq, v]
  rw [mul_zero]
  exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) h.1)
    (add_nonneg (D.charge_nonneg _) (D.charge_nonneg _)))
    (mul_nonneg (by norm_num) (D.e_nonneg _))

theorem ends_le (a : D.Active) (G : Ground X) :
    ∑ e ∈ G.edges, D.ends e ≤ 16 := by
  have r (e : Bond X) : D.ends e = ∑ x, ind (e.Touch x) * D.charge x := by
    have h (x : X) : ind (e.Touch x) = ind (x = e.x) + ind (x = e.y) := by
      by_cases b : x = e.x
      · simp [b,Bond.Touch,e.ne]
      simp [Bond.Touch,b]
    simp only [h,add_mul,sum_add_distrib]
    have t (y : X) : ∑ x, ind (x = y) * D.charge x = D.charge y := by
      rw [sum_eq_single y]
      · simp
      · intro z _ e; simp [e]
      simp
    rw [t,t]
    rfl
  simp_rw [r]
  rw [sum_comm]
  apply le_trans (b := ∑ x, 8*D.charge x)
  · apply sum_le_sum
    intro x _
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (D.charge_nonneg _)
    have d : ∑ e ∈ G.edges, ind (e.Touch x) =
        ((G.edges.filter (fun e => e.Touch x)).card:ℝ) := by
      rw [← sum_boole]
      apply sum_congr rfl
      intro e _
      by_cases t : e.Touch x <;> simp [t]
    rw [d]
    exact_mod_cast G.degree x
  rw [← mul_sum]
  linarith only [D.charges a]

theorem edges_le (a : D.Active) {l m : List I} (b : D.C.order = l ++ m) :
    (l.map D.edgeCharge).sum ≤ 2 := by
  have n : l.Nodup := (List.nodup_append.mp (b ▸ D.C.nodup)).1
  rw [← List.sum_toFinset _ n]
  have r := D.total_e a
  rw [Fintype.sum_prod_type] at r
  apply le_trans _ r
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ l.toFinset)
    (fun i _ _ => sum_nonneg fun x _ => D.e_nonneg (i,x)))
  apply sum_le_sum
  intro i _
  exact single_le_sum (f := fun x => D.e (i,x)) (fun _ _ => D.e_nonneg _) (mem_univ _)

omit [Fintype I] [DecidableEq I] [DecidableEq X] [Fintype X] in
theorem passes_sum {G : Ground X} {edge : I → Bond X} (L : List (List I))
    (g : ∀ l ∈ L, G.Sweep edge l) (f : Bond X → ℝ) :
    (L.flatten.map fun i => f (edge i)).sum = L.length * ∑ e ∈ G.edges, f e := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.flatten_cons,List.map_append,List.sum_append,(g l (by simp)).sum f,
      ih (fun t ht => g t (by simp [ht])),List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

/-- Energy comparison at phase zero. The short initial window uses
the actual fired edges as additional obstacles. -/
theorem static_bound (a : D.Active) {K : ℝ} (h : D.Controlled K) {G : Ground X}
    (L : List (List I)) (g : ∀ l ∈ L, G.Sweep D.C₀.edge l)
    {m : List I} (o : D.C.order = L.flatten ++ m) {q : ℝ} (hq : 0 ≤ q)
    (r : ∀ i, (D.p i).mass true = q) (u : q ≤ 1/2)
    {d : ℝ} (p : 0 < d) (b : d ≤ L.length*q) :
    G.energy (D.walls L.flatten) D.h₀ ≤ 48*K + 6/d := by
  have w := List.sum_le_sum (D.compare_edge h o hq r u)
  rw [List.sum_map_add,List.sum_map_mul_left,List.sum_map_mul_left,
    List.sum_map_mul_left,passes_sum L g (fun e => e.cost (D.walls L.flatten) D.h₀),
    passes_sum L g D.ends] at w
  have kp := h.1
  have y : 0 < (L.length:ℝ)*q := p.trans_le b
  have v : G.energy (D.walls L.flatten) D.h₀ ≤ 48*K + 6/(L.length*q) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ y]
    unfold Ground.energy
    linarith only [w,D.edges_le a o,mul_le_mul_of_nonneg_left (D.ends_le a G)
      (by positivity : (0:ℝ) ≤ 3*q*K*L.length)]
  exact v.trans (by gcongr)

end Crossing
end Gap

end PD3
