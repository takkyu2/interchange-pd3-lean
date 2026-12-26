module

public import PD3.StartLaw

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks Marks Gap Gap.Wind VectorOrder
variable {s η K : ℝ} {n r k m j : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {ρ σ : Equiv.Perm I} {S : Finset I}
  {a : Fin k → I} {y : I → Point 3 n}

open Toth34.Route Current Splice
variable {X : Type} [Fintype X] [DecidableEq X] {π : Equiv.Perm X} {x : I → X}
  {i : I} {t u : ℕ}

def elapsed (π : Equiv.Perm X) (x : I → X) (i : I) (t : ℕ) : ℕ :=
  ∑ j ∈ range t, (lag π (pins x) (x ((Marks.order π x)^[j] i))+1)

omit [DecidableEq I] in
theorem elapsed_mono (π : Equiv.Perm X) (x : I → X) (i : I) : Monotone (elapsed π x i) :=
  fun _ _ h => sum_le_sum_of_subset (range_mono h)

theorem elapsed_lap (π : Equiv.Perm X) (h : Injective x) (i : I) :
    elapsed π x i (ringAt (Marks.order π x) i).card = (orbitIn univ π (x i)).card := by
  let ρ := Marks.order π x
  have d : Set.PairwiseDisjoint (↑(ringAt ρ i) : Set I) (fun j => inputs π (pins x) (x j)) :=
    fun j _ k _ ne => Parts.separated (pinned x j) (pinned x k) (h.ne ne)
  have p := lap_sum ρ.injective (fun z _ => mem_univ (ρ z)) (mem_univ i)
    (fun j => lag π (pins x) (x j)+1)
  rw [← assembles π h i,card_biUnion d]
  exact p.trans (sum_congr rfl fun j _ => (Parts.card π (pinned x j)).symm)

omit [DecidableEq I] in
theorem elapsed_succ (π : Equiv.Perm X) (x : I → X) (i : I) (t : ℕ) :
    elapsed π x i (t+1) = elapsed π x i t +
      (lag π (pins x) (x ((Marks.order π x)^[t] i))+1) := sum_range_succ _ t

omit [DecidableEq I] in
theorem elapsed_arrive (π : Equiv.Perm X) (h : Injective x) (i : I) (t : ℕ) :
    π^[elapsed π x i t] (x i) = x ((Marks.order π x)^[t] i) := by
  induction t with
  | zero => simp [elapsed]
  | succ t ih =>
    rw [elapsed_succ,add_comm,iterate_add_apply,ih,iterate_succ_apply' (Marks.order π x)]
    exact order_next π h _

omit [Fintype X] [DecidableEq X] in
theorem paid_append (π : Equiv.Perm X) (g : X → ℝ) (v : X) (t u : ℕ) :
    paid π g v (t+u) = paid π g v t + paid π g (π^[t] v) u := by
  rw [paid,paid,paid,sum_range_add]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => by rw [add_comm t,iterate_add_apply])

omit [DecidableEq I] in
theorem elapsed_paid (π : Equiv.Perm X) (h : Injective x) (i : I) (t : ℕ) (g : X → ℝ) :
    paid π g (x i) (elapsed π x i t) =
      ∑ j ∈ range t, reward π (pins x) g (x ((Marks.order π x)^[j] i)) := by
  induction t with
  | zero => simp [elapsed,paid]
  | succ t ih => rw [elapsed_succ,paid_append,ih,elapsed_arrive π h,sum_range_succ]; rfl

omit [DecidableEq I] in
theorem receipt_walk (π : Equiv.Perm X) (h : Injective x) (i : I) (t : ℕ)
    (g : X → X → ℝ) :
    ∑ j ∈ range t, receipt π x g ((Marks.order π x)^[j+1] i) =
      paid π (flow π g) (x i) (elapsed π x i t) := by
  rw [elapsed_paid π h]
  exact sum_congr rfl fun j _ => by rw [receipt,iterate_succ_apply',Equiv.symm_apply_apply]; rfl

omit [Fintype X] in
theorem one_pin {P : Finset X} {z : X} (π : Equiv.Perm X) (h : z ∈ P) :
    reward π P (fun q => ind (q ∈ P)) z = 1 := by
  rw [reward,paid,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · exact ind_true h
  rintro (_|j) hj d
  · exact (d rfl).elim
  apply ind_false
  intro e
  have a := lag_le (π := π) (x := z) (k := j) (P := P) e
  have := mem_range.mp hj
  omega

omit [DecidableEq I] in
theorem elapsed_hits (π : Equiv.Perm X) (h : Injective x) (i : I) (t : ℕ) :
    paid π (fun q => ind (q ∈ pins x)) (x i) (elapsed π x i t) = t := by
  rw [elapsed_paid π h]
  simp only [one_pin π (pinned x _),sum_const,card_range,nsmul_eq_mul,mul_one]

end ArcRoot

end PD3
