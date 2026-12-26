module

public import PD3.ResolRoot
public import PD3.ResolPair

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


open Current.Resol

def here (G : Ground X) (x : X) (R : ℕ) (o u : Environment I) :=
  ∀ i, G.dist x (D.C.edge i).x ≤ R → o.1 i = u.1 i ∧ o.2 i = u.2 i

def vicinity (G : Ground X) (x : X) (R : ℕ) :=
  univ.filter fun i => G.dist x (D.C.edge i).x ≤ R

def rateVolume (R : ℕ) : ℝ := (2*(R:ℝ)+1)^3

variable {q δ M : ℝ} {o u : Environment I}
  {f : I → ℝ} {T : ℕ} {x y : X}

omit [Fintype X] [DecidableEq X] in
theorem here_patch (G : Ground X) (x : X) (R : ℕ) (o u : Environment I) :
    D.here G x R (patch (D.vicinity G x R) o u) o := by
  intro i a
  simp [Resol.patch,blend,vicinity,a]

variable (C : Chart 3 N G)
include C

omit [DecidableEq X] in
theorem here_away (d : y ∉ ball G x (2*R)) (o u : Environment I) :
    D.here G y R (patch (D.vicinity G x R) o u) u := by
  intro i a
  have b : ¬G.dist x (D.C.edge i).x ≤ R := by
    intro k
    exact d (mem_ball.mpr ((C.triangle k ((C.symm ..).trans_le a)).trans (by omega)))
  simp [Resol.patch,blend,vicinity,b]

omit [DecidableEq X] in
theorem count_ball (x : X) (T : ℕ) : ((ball G x T).card:ℝ) ≤ rateVolume T := by
  unfold rateVolume
  exact_mod_cast C.ball_card x T

omit [DecidableEq X] in
theorem spread_ball (q low : ℝ) (x : X) (T R : ℕ)
    (F : X → Environment I → ℝ) (A : X → Environment I → Prop)
    (n : 0 ≤ M) (d : 0 ≤ δ) (a : ∀ y w, |F y w| ≤ M)
    (e : ∀ y w v, D.here G y R w v → ¬A y w → ¬A y v → |F y w - F y v| ≤ δ) :
    let μ := ensemble I q low
    spread μ (fun w => ∑ y ∈ ball G x T, F y w) ≤
      rangeCost (rateVolume T) (rateVolume (2*R)) M δ
        (∑ y ∈ ball G x T, μ.prob (A y)) := by
  intro μ
  apply le_trans _ (rangeCost_mono (Nat.cast_nonneg _) (by unfold rateVolume; positivity) n d
    (sum_nonneg fun _ _ => (μ.prob_mem _).1) (count_ball C x T) le_rfl le_rfl le_rfl le_rfl)
  refine spread_swaps μ _ _ _ (fun y => ball G y (2*R)) (fun y => count_ball C y _) n d a ?_
  intro y z k
  exact ⟨_,patch_preserves q low (D.vicinity G y R),
    fun w v => e y _ _ (D.here_patch G y R w v),
    fun w v => e z _ _ (D.here_away C k w v)⟩


def screenCost (V : ℝ) (T R : ℕ) (M δ η B : ℝ) :=
  2*rangeCost (rateVolume T) (rateVolume (2*R)) M δ B + 2*(V*η)^2

omit [DecidableEq X] in
theorem spread_field (q low : ℝ) (x : X) (T R : ℕ) {η : ℝ}
    (F : X → Environment I → ℝ) (A : X → Environment I → Prop)
    (n : 0 ≤ M) (d : 0 ≤ δ) (v : 0 ≤ η)
    (a : ∀ y w, |F y w| ≤ M)
    (e : ∀ y w u, D.here G y R w u → ¬A y w → ¬A y u → |F y w - F y u| ≤ δ)
    (k : ∀ y w, T < G.dist x y → |F y w| ≤ η) :
    let μ := ensemble I q low
    spread μ (fun w => ∑ y, F y w) ≤
      screenCost (vol X) T R M δ η (∑ y ∈ ball G x T, μ.prob (A y)) := by
  intro μ
  have i (w : Environment I) :
      |(∑ y, F y w) - ∑ y ∈ ball G x T, F y w| ≤ vol X * η := by
    rw [← sum_sdiff (subset_univ (ball G x T)) (f := fun y => F y w),add_sub_cancel_right]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ η (fun y h =>
      k y w (lt_of_not_ge (mt mem_ball.mpr (mem_sdiff.mp h).2)))).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) v
  exact (spread_close μ (fun w _ => i w)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (D.spread_ball C q low x T R F A n d a e)
      (by norm_num)) le_rfl)


end Probe
end Gap

end PD3
