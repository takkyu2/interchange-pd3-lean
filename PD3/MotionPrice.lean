module

public import PD3.ReverseMotion

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Alarm

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J j k r R : ℕ} (C : Chart 3 N G) {q : ℝ}


theorem or_le {Ω : Type*} [Fintype Ω] (μ : Law Ω) (A D : Ω → Prop) :
    μ.prob (fun w => A w ∨ D w) ≤ μ.prob A + μ.prob D := by
  unfold Law.prob
  rw [← Law.add]
  exact μ.mono fun _ => ind_or _ _

variable (S : Schedule I X) (p : I → Law Bool)

omit [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] in
theorem fire_cost (w : I → Bool) (l : List I) (x : X) :
    ind (fired S l w x) ≤
      (l.map fun i => ind ((S.edge i).Touch x)*ind (w i = true)).sum := by
  induction l with
  | nil => simp [fired]
  | cons i l ih =>
    have g : fired S (i::l) w x ↔ ((S.edge i).Touch x ∧ w i = true) ∨ fired S l w x := by
      simp [fired,or_and_right,exists_or]
    rw [g,List.map_cons,List.sum_cons,← ind_and]
    exact (ind_or ..).trans (add_le_add le_rfl ih)

omit [Fintype X] [DecidableEq X] in
theorem fires_price (u : ∀ i, (p i).mass true = q) (l : List I) (x : X) :
    (joint p).prob (fun w => fired S l w x) ≤ q * (l.map fun i => ind ((S.edge i).Touch x)).sum := by
  refine ((joint p).mono (fun w => fire_cost S w l x)).trans ?_
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Law.add,Law.const_mul]
    rw [joint_eval p i (fun b => ind (b = true))]
    have r : (p i).E (fun b => ind (b = true)) = q := by simp [Law.E,u]
    rw [r,mul_add,mul_comm _ q]
    exact add_le_add le_rfl ih

omit [Fintype X] [DecidableEq X] in
theorem fire_bound (u : ∀ i, (p i).mass true = q) (a : 0 ≤ q) (L : List (List I))
    (s : ∀ l ∈ L, G.Sweep S.edge l) (x : X) :
    (joint p).prob (fun w => fired S L.flatten w x) ≤ 8 * (L.length*q) := by
  have k : (L.flatten.map fun i => ind ((S.edge i).Touch x)).sum ≤ 8*L.length := by
    induction L with
    | nil => simp
    | cons l L ih =>
      rw [List.flatten_cons,List.map_append,List.sum_append,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [(s l (by simp)).touch x,ih (fun t ht => s t (by simp [ht]))]
  exact (fires_price S p u _ _).trans ((mul_le_mul_of_nonneg_left k a).trans_eq (by ring))

open Real in
omit [Fintype X] in
theorem rapid_price (u : ∀ i, (p i).mass true = q) (a : 0 ≤ q) (b : q ≤ 1/128)
    (L : List (List I)) (s : ∀ l ∈ L, G.Sweep S.edge l) (o : S.order = L.flatten)
    (k : 256*(L.length*q) ≤ R) (x : X) :
    (joint p).prob (fun w => rapid G R q S w x) ≤ exp (-(R:ℝ)/4) := by
  have h (w : I → Bool) : ind (rapid G R q S w x) ≤ G.escape S.edge q S.order.reverse R w x := by
    by_cases e : rapid G R q S w x
    · rw [ind_true e]
      exact e w (fun _ _ => rfl)
    rw [ind_false e]
    exact G.escape_nonneg S.edge a _ _ _ _
  refine ((joint p).mono h).trans ?_
  let M := (L.map List.reverse).reverse
  have d : S.order.reverse = M.flatten := by simp [M,o,List.reverse_flatten]
  have l : ∀ i ∈ M, G.Sweep S.edge i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hi)
    exact (s _ hj).rev
  have e (y) : G.far x R y ≤ G.weight x R y := by
    by_cases t : R < G.dist x y
    · rw [Ground.far,ind_true t,Ground.weight,one_le_exp_iff]
      have g : (R:ℝ) < G.dist x y := by exact_mod_cast t
      linarith
    rw [Ground.far,ind_false t]
    exact (G.weight_pos ..).le
  unfold Ground.escape
  rw [grow.anneal S.edge q p u S.order.reverse (List.nodup_reverse.mpr S.nodup),d]
  apply (grow.mono (r := fun _ => 2*q) (fun _ => by positivity) _ e x).trans
  apply (Ground.growth a b M l x R x).trans
  rw [Ground.weight,G.self,Nat.cast_zero,← exp_add,exp_le_exp]
  simp only [M,List.length_reverse,List.length_map]
  linarith

def localRate (R : ℕ) (d : ℝ) :=
  ((2*((R:ℝ)+16)+1)^3)*(Real.exp (-(R:ℝ)/4) + 8*d)

include C in
theorem hot_price (u : ∀ i, (p i).mass true = q) (a : 0 ≤ q) (b : q ≤ 1/128)
    (L W : List (List I)) (s : ∀ l ∈ L, G.Sweep S.edge l) (o : S.order = L.flatten)
    (k : 256*(L.length*q) ≤ R) (z : ∀ l ∈ W, G.Sweep S.edge l) {d : ℝ} (w : W.length*q ≤ d)
    (x : X) : (joint p).prob (fun v => x ∈ hot G R q S W.flatten v) ≤ localRate R d := by
  have t (y : X) : (joint p).prob (fun v => rapid G R q S v y ∨ fired S W.flatten v y) ≤
      Real.exp (-(R:ℝ)/4) + 8*d :=
    (or_le (joint p) (fun v => rapid G R q S v y)
      (fun v => fired S W.flatten v y)).trans (add_le_add (rapid_price S p u a b L s o k y)
        ((fire_bound S p u a W z y).trans (by gcongr)))
  refine ((joint p).prob_le_sum (ball G x (R+16))
    (fun y v => rapid G R q S v y ∨ fired S W.flatten v y)
    (fun v h => hot_iff.mp h)).trans ((sum_le_sum fun y _ => t y).trans ?_)
  rw [sum_const,nsmul_eq_mul,localRate]
  have := (mul_nonneg (Nat.cast_nonneg _) a).trans w
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast C.ball_card x (R+16)) (by positivity)

end Alarm
end Gap

end PD3
