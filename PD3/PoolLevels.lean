module

public import PD3.PoolSegment

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Pool

open Toth34 Toth34.Readers
variable {Ω A B C : Type} [Fintype Ω] (P : Law Ω) {F : Ω → A} {G : Ω → B}
  {H : Ω → C} {f g : Ω → ℝ} {x y : Ω} {a b t : ℝ}

variable {M N R : ℕ} {s : ℕ → Ω → Ω}

open Harmonic
variable {ι : Type} [Fintype ι] {K : ℕ} {L : ℕ → Type}

theorem clip_loss (hb : 0 ≤ b) (f : Ω → ℝ) :
    norm₁ P (f - clip b ∘ f) = P.E (fun x => max 0 (|f x|-b)) := by
  apply P.congr
  intro x
  simp only [Pi.sub_apply,comp_apply]
  rcases le_or_gt |f x| b with h|h
  · rw [clip_eq h,max_eq_left (by linarith : |f x|-b ≤ 0),sub_self,abs_zero]
  rw [max_eq_right (by linarith : 0 ≤ |f x|-b)]
  rcases le_total 0 (f x) with p|p
  · rw [abs_of_nonneg p] at h ⊢
    rw [clip_pos hb h.le,abs_of_nonneg (by linarith : 0 ≤ f x-b)]
  rw [abs_of_nonpos p] at h ⊢
  rw [clip_neg hb (by linarith),abs_of_nonpos (by linarith : f x- -b ≤ 0)]
  ring

theorem select_level (F : ∀ j, Ω → L j) (h : ∀ j < K, Refines (F (j+1)) (F j))
    (f : ι → Ω → ℝ) (hf : ∀ i x, 0 < P.mass x → |f i x| ≤ b)
    (r : (Fintype.card ι:ℝ)*b^2 < K*a^2) :
    ∃ j < K, ∀ i, score P (F (j+1)) (f i) - score P (F j) (f i) ≤ a^2 := by
  let z := fun j => ∑ i, score P (F j) (f i)
  have k : z K ≤ (Fintype.card ι:ℝ) * b^2 := by
    rw [← card_univ,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i _ => (score_le P _ _).trans ?_
    rw [← P.const (b^2)]
    refine P.mono_on fun x hx => ?_
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf i x hx) 2

  have u : 0 ≤ z 0 := sum_nonneg fun _ _ => P.nonneg_E fun _ => sq_nonneg _
  have d : ∃ j < K, z (j+1)-z j ≤ a^2 := by
    by_contra! c
    have l := sum_le_sum (s := range K) fun j hj => (c j (mem_range.mp hj)).le
    rw [sum_const,card_range,nsmul_eq_mul,sum_range_sub z] at l
    linarith
  obtain ⟨j,hj,m⟩ := d
  refine ⟨j,hj,fun i => ?_⟩
  unfold z at m
  rw [← sum_sub_distrib] at m
  refine le_trans ?_ m
  exact single_le_sum (fun v _ => sub_nonneg.mpr (score_mono P (h j hj) (f v))) (mem_univ i)

theorem segment_bound (l : N ≤ R) (w : Mix P F s M R b a)
    (k : ∀ i < R, Preserves P (s i))
    (h : Refines G F) (j : ∀ i < R, Refines (G ∘ s i) H)
    (f : Ω → ℝ) (v : P.E f = 0) (hb : 0 ≤ b)
    (e : norm₁ P (f - clip b ∘ f) ≤ a) (ha : 0 ≤ a)
    (r : (2*(M:ℝ)+1)*b^2 ≤ R*a^2)
    (m : score P G (clip b ∘ f) - score P F (clip b ∘ f) ≤ a^2) :
    norm₁ P (avg P H (fun x => ∑ i ∈ range N, f (s i x))) ≤ 4*R*a := by
  have c : |P.E (clip b ∘ f)| ≤ a := by
    have u : |P.E (fun x => f x - (clip b ∘ f) x)| ≤ a := (exp_abs P _).trans e
    rwa [Law.sub,v,zero_sub,abs_neg] at u
  have y := short_sum P l w k h j (fun _ _ => clip_range hb _) c ha r m
  refine (norm_sub P _ _).trans ((add_le_add
    (difference_norm P N (fun i hi => k i (hi.trans_le l)) e H) y).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr l) ha]

end Gap.Pool

end PD3
