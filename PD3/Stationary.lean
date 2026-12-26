module

public import PD3.InfiniteCondition

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

def shiftedTrace (j : ℕ) (x : ℕ → Loc) (k : ℕ) := x (j + k) - x j

def wordTrace (n : ℕ) (w : List Bond3) (x : Loc) (k : ℕ) :=
  ∑ i ∈ range k, wordLift n w ((execute n w)^[i] x)

theorem trace_shift (n j : ℕ) (w : List Bond3) (x : Loc) :
    shiftedTrace j (wordTrace n w x) = wordTrace n w ((execute n w)^[j] x) := by
  funext k
  unfold shiftedTrace wordTrace
  rw [sum_range_add,add_sub_cancel_left]
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm j i,iterate_add_apply]

theorem long_shift {X : Type} {f : X → X} (hf : Injective f) (x : X) (t j : ℕ) :
    Long f (f^[j] x) t ↔ Long f x t := by
  have a (i : ℕ) : f^[i+1] (f^[j] x) = f^[j] (f^[i+1] x) := by
    rw [← iterate_add_apply,add_comm,iterate_add_apply]
  simp only [Long,Ne,a,(hf.iterate j).eq_iff]

theorem translated_trace {n : ℕ} {p : Equiv.Perm Loc} (hp : Translation n p)
    {w : List Bond3} (hw : ∀ e ∈ w, e ∈ bonds 3 n) (x : Loc) :
    wordTrace n (w.map (bondMap p)) (p x) = wordTrace n w x := by
  funext k
  unfold wordTrace execute
  refine sum_congr rfl fun i _ => ?_
  rw [← (hp.conjugates hw).iterate_right i x]
  ext d
  have h := translated_score hp hw (fun z => 1 * (z d:ℝ))
    ((Period.transact (endpoint n) w)^[i] x)
  rw [score_linear,score_linear,one_mul,one_mul] at h
  exact_mod_cast h

def atSite (n t j : ℕ) (F : (ℕ → Loc) → ℝ) (w : List Bond3) (x : Loc) :=
  if Long (execute n w) x t then F (shiftedTrace j (wordTrace n w x)) else 0

theorem homogeneous_trace (n t k j : ℕ) (F : (ℕ → Loc) → ℝ)
    {x : Loc} (hx : x ∈ sites 3 n) :
    (∑ w ∈ words (bonds 3 n) k, atSite n t j F w x) =
      ∑ w ∈ words (bonds 3 n) k, atSite n t j F w 0 := by
  obtain ⟨p,rfl,hp⟩ := move_origin hx
  have a := sum_reindex (words (bonds 3 n) k) (List.map (bondMap p))
    (List.map_injective_iff.mpr (bondMap p).injective)
    (fun _ h => map_mem_words hp h) (fun w => atSite n t j F w (p 0))
  refine a.symm.trans (sum_congr rfl fun w hw => ?_)
  have b := (mem_words.mp hw).2
  unfold atSite execute
  simp only [hp.long_iff b,translated_trace hp b]

theorem shift_sum (n t k j : ℕ) (F : (ℕ → Loc) → ℝ) :
    (∑ w ∈ words (bonds 3 n) k, atSite n t j F w 0) =
      ∑ w ∈ words (bonds 3 n) k, atSite n t 0 F w 0 := by
  let A := sites 3 n
  let B := words (bonds 3 n) k
  have a (r : ℕ) :
      (A.card:ℝ) * ∑ w ∈ B, atSite n t r F w 0 =
        ∑ w ∈ B, ∑ x ∈ A, atSite n t r F w x := by
    rw [sum_comm (s := B),sum_congr rfl
      (fun x hx => homogeneous_trace n t k r F hx), sum_const,nsmul_eq_mul]
  apply mul_left_cancel₀ (show (A.card:ℝ) ≠ 0 by exact_mod_cast (sites_card_pos 3 n).ne')
  refine (a j).trans ((sum_congr rfl ?_).trans (a 0).symm)
  intro w hw
  have b := sum_reindex A ((execute n w)^[j]) ((execute_inj n w).iterate _)
    (fun _ hx => iterate_mem (execute_mem (mem_words.mp hw).2) hx j) (atSite n t 0 F w)
  refine (sum_congr rfl ?_).trans b
  intro x _
  simp only [atSite,trace_shift,long_shift (execute_inj n w),iterate_zero_apply]

theorem shifted_zero {x : ℕ → Loc} (h : x 0 = 0) : shiftedTrace 0 x = x := by
  funext k
  simp [shiftedTrace,h]

theorem shift_integral {s : ℝ} (hs : 0 < s) (n t j : ℕ) (F : (ℕ → Loc) → ℝ)
    (hi : ∀ r, Integrable (fun ω => F (shiftedTrace r (S s n ω 0))) (law 3 s)) :
    (∫ ω in surviving s n t, F (shiftedTrace j (S s n ω 0)) ∂law 3 s) =
      ∫ ω in surviving s n t, F (shiftedTrace 0 (S s n ω 0)) ∂law 3 s := by
  let f := fun r w => atSite n t r F w 0
  have e (r) : (surviving s n t).indicator (fun ω => F (shiftedTrace r (S s n ω 0))) =
      fun ω => f r (history s n ω) := by
    funext ω
    have he : wordTrace n (history s n ω) 0 = S s n ω 0 := trace_history s n ω
    simp [f,Set.indicator,surviving,atSite,he,execute,box_word]
  have d : Pairwise (Disjoint on block s n) := by
    intro a b h
    exact Set.disjoint_left.mpr fun _ r q => h (r.symm.trans q)
  have a (r) := hasSum_integral_iUnion (block_measurable s n) d
    (((hi r).indicator (surviving_meas s n t)).integrableOn)
  have all : (⋃ k, block s n k) = Set.univ := by ext; simp [block]
  simp only [all,setIntegral_univ,e] at a
  simp only [← integral_indicator (surviving_meas s n t),e]
  refine (a j).unique ((a 0).congr_fun fun k => ?_)
  rw [(block_integral hs n k (f j)).2,(block_integral hs n k (f 0)).2]
  unfold f
  rw [shift_sum]

end PD3
