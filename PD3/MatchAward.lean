module

public import PD3.MatchAccount

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Harmonic (Vertex around moving)
namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}

variable {δ β : ℝ} {J : Root n s m → Ω}

def picked (P : Panel Ω s m) (ω : Ω) := P.keep ω ∧ 0 < P.prob.mass ω

def lossAt (P : Panel Ω s m) (α : Fin 3) (R : ℕ) (δ : ℝ) (ω : Ω) (x : Root n s m) :=
  let T := sample P.setup x.1
  Harmonic.loss T.bare T.p R δ (around R x.2) (P.render α ω x)

def award (P : Panel Ω s m) (α : Fin 3) (R : ℕ) (δ : ℝ) (ω : Ω) :=
  if P.picked ω then P.lossAt α R δ ω (P.src ω).2.2 else 0

theorem lossAt_nn (P : Panel Ω s m) (α : Fin 3) (R : ℕ) (δ : ℝ) (ω : Ω) (x : Root n s m) :
    0 ≤ P.lossAt α R δ ω x :=
  sum_nonneg fun _ _ => Law.nonneg_E _ fun _ =>
    mul_nonneg (Harmonic.bump_range _).1 (sq_nonneg _)

theorem Includes.award_eq (e : P.Includes l J) (q : P.picked (J x))
    (α : Fin 3) (R : ℕ) (δ : ℝ) :
    P.award α R δ (J x) = P.lossAt α R δ (J x) x := by
  rw [award,ite_eq_left q,e]

theorem Includes.pay (e : P.Includes l J) (h : P.ClearFor D (R+3))
    (q : P.picked (J x)) (vr : 0 < R) (α : Fin 3) :
    let T := sample P.setup x.1
    Harmonic.expense T.bare T.p moving (around R x.2) (P.render α (J x) x) ≤
      P.supply α (R+2) (J x) := by
  refine ((e.uses h q.1).expense_le h.2.2.2 q.2 vr α).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,supply,actual,ind_true q.1,one_mul,e]
  rfl

set_option maxHeartbeats 450000 in
theorem Includes.award_sum (e : P.Includes l J) (h : P.ClearFor D (R+3))
    (a : Ready P.setup l) (vr : 0 < R) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (α : Fin 3) (o : draw n s m) :
    (∑ y, P.award α R δ (J (o,y))) ≤
      δ * (500*volume R * (∑ i, prize P.setup l i o) +
        2501 * (∑ y, P.supply α (R+2) (J (o,y)))) := by
  let Z := {y : Point 3 n // P.picked (J (o,y))}
  let c : Z → Point 3 n := fun y => y.val
  let U := fun y : Z => P.render α (J (o,c y)) (o,c y)
  have t (y : Z) := e.uses h y.property.1
  by_cases r : Nonempty Z
  · obtain ⟨z⟩ := r
    have f := (t z).size
    have q := site_group a (t z).2.1.1 (c := c) (u := U) Subtype.val_injective vr
      (by omega) hd hu (fun y => (t y).caloric α vr) (fun y j v m =>
        (t y).zero α ((Harmonic.location_close vr m).trans (by omega)) v)
    refine le_trans ?_ (q.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))) hd))
    · refine cover_sum c (fun y => P.lossAt_nn α R δ (J (o,c y)) (o,c y)) ?_
      intro y hy
      have b : P.picked (J (o,y)) := by
        by_contra b
        rw [award,ite_eq_right b] at hy
        exact (lt_irrefl _ hy)
      exact ⟨⟨y,b⟩,rfl,(e.award_eq b α R δ).le⟩
    refine (sum_le_sum (s := univ) (fun (y : Z) _ => e.pay h y.property vr α)).trans ?_
    exact sum_inject (d := c) (g := fun y => P.supply α (R+2) (J (o,y)))
      Subtype.val_injective (fun _ => P.supply_nn ..)
  have m (y : Point 3 n) : ¬P.picked (J (o,y)) := fun g => r ⟨⟨y,g⟩⟩
  simp only [award,ite_eq_right (m _),sum_const_zero]
  exact mul_nonneg hd (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (volume_pos _).le)
    (sum_nonneg fun i _ => prize_nn a i o))
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => supply_nn ..)))

theorem prize_sum_mean (a : Funded A β ρ l) :
    (lot n s ρ A.p m).E (fun o => ∑ i, prize A l i o) ≤ V n * (3*β) := by
  rw [Law.sum]
  refine (sum_le_sum (s := univ) fun i _ => a.2.2.2.2.2.2.2.1 i).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem Includes.award_mean (e : P.Includes l J) (h : P.ClearFor D (R+3))
    (a : Funded P.setup β ρ l) (vr : 0 < R) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (α : Fin 3) :
    let μ := rooted (lot n s ρ P.setup.p m)
    μ.E (fun x => P.award α R δ (J x)) ≤
      δ * (1500*volume R * β + 2501 * μ.E (fun x => P.supply α (R+2) (J x))) := by
  dsimp only
  rw [root_mean,root_mean]
  refine (div_le_div_of_nonneg_right (Law.mono _ (e.award_sum h a.1 vr hd hu α))
    (V_pos n).le).trans ?_
  rw [Law.const_mul,Law.add,Law.const_mul,Law.const_mul,mul_div_assoc,add_div,mul_div_assoc,
    mul_div_assoc 2501]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hd
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ (V_pos n)).mpr
    ((prize_sum_mean a).trans_eq (mul_comm _ _)))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 500) (volume_pos R).le)).trans_eq (by ring)

end Panel
end Gap.Sync

end PD3
