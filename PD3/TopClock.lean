module

public import PD3.ClockGrid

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

variable {z w : X} {M G l : ℕ}

theorem size_physical (s : ℝ) (n : ℕ) (ω : Ω) (v : Point 3 n) :
    (orbitIn univ (physical s n ω) v).card = (classAt s n ω v).card := by
  have e (a : ℕ) : a < (orbitIn univ (physical s n ω) v).card ↔ a < (classAt s n ω v).card :=
    (long_iff (physical s n ω).injective (fun _ _ => mem_univ _) (mem_univ v) a).symm.trans
      ((Pulse.long_physical s n ω v a).trans
        (long_iff (box_inj s n ω) (box_mem s n ω) v.property a))
  exact le_antisymm (le_of_not_gt (fun u => (lt_irrefl _) ((e _).mp u)))
    (le_of_not_gt (fun u => (lt_irrefl _) ((e _).mpr u)))

def center (s : ℝ) (n : ℕ) (ω : Ω) (j : ℕ) : Point 3 n :=
  if h : ∃ z : Point 3 n, classAt s n ω z = cycleAt s n ω j then h.choose
  else Classical.arbitrary _

theorem center_eq {z : Point 3 n} (d : classAt s n ω z = cycleAt s n ω j) :
    classAt s n ω (center s n ω j) = cycleAt s n ω j := by
  have b : ∃ z : Point 3 n, classAt s n ω z = cycleAt s n ω j := ⟨_,d⟩
  rw [center,dite_eq_left b]
  exact b.choose_spec

def clocks (s : ℝ) (n k M G : ℕ) (ω : Ω) (y : I → Point 3 n) :=
  ∑ j : Fin k, gridError (physical s n ω) (center s n ω j.val) M G y

omit [DecidableEq I] in
theorem clocks_nn : 0 ≤ clocks s n k M G ω y := sum_nonneg fun _ _ => grid_nn ..

theorem clocks_avg [Nonempty I] (s : ℝ) (n k M G : ℕ) (ω : Ω) :
    (batch I (Point 3 n)).E (clocks s n k M G ω) ≤
      k * ((G+2:ℝ)*noise (Fintype.card I)) := by
  unfold clocks
  rw [Law.sum _ univ (fun j : Fin k => gridError (physical s n ω) (center s n ω j.val) M G)]
  refine (sum_le_sum (g := fun _ => (G+2:ℝ)*noise (Fintype.card I)) fun j _ =>
    grid_avg ..).trans_eq ?_
  simp


theorem clock_span (h : Fintype.card X ≤ G*M) (p : 0 < M) (d : Injective x)
    (a : x i ∈ orbitIn univ π z)
    (e : (orbitIn univ π (x i)).card = (orbitIn univ π z).card)
    (l : t ≤ (ringAt (Marks.order π x) i).card) :
    |(t:ℝ)/vol I - elapsed π x i t / vol X| ≤ 3 * (gridError π z M G x + M / vol X) := by
  have v := (elapsed_mono π x i l).trans_eq ((elapsed_lap π d i).trans e)
  have f := clock_any h p a v x
  rw [elapsed_error π d] at f
  exact f

theorem clock_top (h : volumeN n ≤ G*M) (p : 0 < M) (d : Injective y)
    (a : i ∈ bucket s n ω y j) (b : j < k)
    (l : t ≤ (ringAt (Marks.order (physical s n ω) y) i).card) :
    |(t:ℝ)/vol I - elapsed (physical s n ω) y i t / V n| ≤
      3 * (clocks s n k M G ω y + M / V n) := by
  have e : classAt s n ω (y i) = cycleAt s n ω j := (mem_filter.mp a).2
  let z := center s n ω j
  let π := physical s n ω
  have c : classAt s n ω z = cycleAt s n ω j := center_eq e
  have u : y i ∈ orbitIn univ π z := (class_mem ..).mpr ((class_eq ..).mpr (e.trans c.symm))
  have w : (orbitIn univ π (y i)).card = (orbitIn univ π z).card :=
    (size_physical s n ω (y i)).trans ((congrArg card (e.trans c.symm)).trans
      (size_physical s n ω z).symm)
  have g : Fintype.card (Point 3 n) ≤ G*M := by rwa [Fintype.card_coe,size_eq]
  have f := clock_span g p d u w l
  rw [vol_eq] at f
  have q := single_le_sum (f := fun i : Fin k => gridError π (center s n ω i.val) M G y)
      (fun i _ => grid_nn π (center s n ω i.val) M G y) (mem_univ (⟨j,b⟩ : Fin k))
  have q' := add_le_add q (le_refl ((M:ℝ)/V n))
  exact f.trans (mul_le_mul_of_nonneg_left q' (by norm_num : (0:ℝ) ≤ 3))

end ArcRoot

end PD3
