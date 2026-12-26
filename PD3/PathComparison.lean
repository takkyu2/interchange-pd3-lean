module

public import PD3.PathPrice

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

open Equiv
variable {i : I} {u v : unitInterval} {b : I → R3}

open TraceArc PD3.Dyadic
variable {G M H : ℕ}

variable {L Q ε : ℝ} {R : ℕ → ℕ}


open Separation
variable {F : Reader k}


theorem fit_grid {Q : ℕ → ℝ} (b : Polylog Q) (c : ∀ᶠ n in atTop, 0 < Q n) :
    ∃ G M : ℕ → ℕ, Polylog (fun n => (G n:ℝ)) ∧
      (∀ n, volumeN n ≤ G n * M n ∧ 0 < M n) ∧
      Tendsto (fun n => Q n * (M n / V n)) atTop (𝓝 0) := by
  obtain ⟨G,p,y,z⟩ := choose_batch b
  let M (n : ℕ) := ⌈V n / G n⌉₊
  refine ⟨G,M,y,fun n => ?_,?_⟩
  · have a : 0 < (G n:ℝ) := Nat.cast_pos.mpr (p n)
    refine ⟨?_,Nat.ceil_pos.mpr (div_pos (V_pos n) a)⟩
    have d : V n ≤ (M n:ℝ)*G n := (div_le_iff₀ a).mp (Nat.le_ceil _)
    rw [mul_comm] at d
    exact_mod_cast (show (volumeN n:ℝ) ≤ (G n:ℝ)*M n from d)
  have t := z.add (volume_small.prod b).limit
  rw [add_zero] at t
  refine squeeze_zero' ?_ ?_ t
  · filter_upwards [c] with n v
    exact mul_nonneg v.le (div_nonneg (Nat.cast_nonneg _) (V_pos n).le)
  filter_upwards [c] with n v
  have e := Nat.ceil_lt_add_one (div_nonneg (V_pos n).le (Nat.cast_nonneg (α := ℝ) (G n)))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ v.le
  refine (div_le_div_of_nonneg_right e.le (V_pos n).le).trans ?_
  rw [add_div,div_right_comm,div_self (V_pos n).ne']
  exact add_le_add (noise_ge _) le_rfl

theorem cheap_toll {Q : ℕ → ℝ} (b : Polylog Q) (c : ∀ᶠ n in atTop, 0 < Q n)
    (k : ℕ) :
    ∃ G M : ℕ → ℕ, (∀ n, volumeN n ≤ G n * M n ∧ 0 < M n) ∧
      ∀ᶠ q : ℕ in atTop, Tendsto (fun n =>
        4 * Q n * toll k (Fin (logRank q n)) n (M n) (G n)) atTop (𝓝 0) := by
  obtain ⟨G,M,a,h,w⟩ := fit_grid b c
  refine ⟨G,M,h,?_⟩
  filter_upwards [noise_wide b,noise_wide (b.mul (a.add (slow_const 2)))] with q u v
  have z : Tendsto (fun n => Q n * (1/(logRank q n:ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ u
    · filter_upwards [c] with n t; positivity
    filter_upwards [c] with n t
    exact mul_le_mul_of_nonneg_left (noise_ge _) t.le
  have l := ((((v.const_mul (k:ℝ)).add w).const_mul 6).add z).add (volume_small.prod b).limit
  have y := l.const_mul 4
  simp only [mul_zero,zero_add] at y
  refine y.congr fun n => ?_
  simp only [toll,timing,vol,Fintype.card_fin]
  ring

def Compares (s : ℝ) (R : ℕ → ℕ) : Prop :=
  ∀ k (F : Reader k) (L : ℝ), 0 ≤ L → Light F → Stable F L → ∀ᶠ q in atTop,
    Tendsto (fun n => testAt s n k (read F) -
      avg s n (R n) (display (I := Fin (logRank q n)) F)) atTop (𝓝 0)

theorem compare_paths :
    ∀ᶠ s : ℝ in atTop, ∀ m R, admissible m R →
      BatchSmall (fun q => budgetAvg s R (logRank q)) → Compares s R := by
  obtain ⟨s₀,_,init⟩ := ranked_and_mass
  filter_upwards [choose_crest,eventually_ge_atTop s₀,eventually_gt_atTop 0] with s h r hs
  obtain ⟨_,p,g,_,_,_⟩ := init s r
  obtain ⟨Q,H,b,c,t⟩ := h _ (slow_const 1)
  simp only [one_mul] at t
  intro m R a d k F L z f e
  obtain ⟨G,M,v,u⟩ := cheap_toll b (c.mono fun _ w => w.1) k
  filter_upwards [u,d.limit] with q y j
  have l := ((swing_limit hs t).const_mul L).add y
  rw [mul_zero,zero_add] at l
  refine resolve_zero (U := fun _ => L) g p a j (by simpa using j.const_mul L) l k ?_
  intro η i
  filter_upwards [c,logRank_pos q] with n x nn ar
  let _ : Nonempty (Fin (logRank q n)) := ⟨⟨0,nn⟩⟩
  exact path_price hs i ar (v n).1 (v n).2 x.2.1 x.1 x.2.2 z f e

end ArcRoot

end PD3
