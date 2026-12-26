module

public import PD3.OneLeg

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real

theorem center_mem (n : ℕ) : (0:Loc) ∈ sites 3 n := by
  apply sites_mem.mpr
  intro i
  simp only [Pi.zero_apply,hi,lo]
  omega

def execute (n : ℕ) (w : List Bond3) := Period.transact (endpoint n) w

theorem execute_inj (n : ℕ) (w : List Bond3) : Injective (execute n w) := by
  induction w with
  | nil => exact injective_id
  | cons e w ih => exact ih.comp (Equiv.swap e.1 (endpoint n e)).injective

theorem execute_mem {n : ℕ} {w : List Bond3} (hw : ∀ e ∈ w, e ∈ bonds 3 n)
    (x : Loc) (hx : x ∈ sites 3 n) : execute n w x ∈ sites 3 n := by
  induction w generalizing x with
  | nil => exact hx
  | cons e w ih =>
    exact ih (fun _ a => hw _ (List.mem_cons_of_mem e a)) _
      (swap_mem (hw e (List.mem_cons_self ..)) x hx)

theorem map_mem_words {n k : ℕ} {p : Equiv.Perm Loc} (hp : Translation n p)
    {w : List Bond3} (hw : w ∈ words (bonds 3 n) k) :
    w.map (bondMap p) ∈ words (bonds 3 n) k := by
  rw [mem_words] at hw ⊢
  refine ⟨by simp [hw.1],?_⟩
  intro e he
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  exact (hp.mem_bonds z).mpr (hw.2 z hz)

theorem sum_reindex {X : Type*} (A : Finset X) (f : X → X) (hi : Injective f)
    (hm : ∀ x ∈ A, f x ∈ A) (g : X → ℝ) :
    ∑ x ∈ A, g (f x) = ∑ x ∈ A, g x := by
  have e : A.image f = A := by
    apply eq_of_subset_of_card_le
    · rintro x hx
      obtain ⟨a,h,rfl⟩ := mem_image.mp hx
      exact hm a h
    rw [card_image_of_injective _ hi]
  calc
    _ = ∑ x ∈ A.image f, g x := (sum_image hi.injOn).symm
    _ = _ := by rw [e]

theorem translated_score {n : ℕ} {p : Equiv.Perm Loc} (hp : Translation n p)
    {w : List Bond3} (hw : ∀ e ∈ w, e ∈ bonds 3 n) (g : Loc → ℝ) (x : Loc) :
    score n g (w.map (bondMap p)) (p x) = score n g w x := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    have he := hw e (List.mem_cons_self ..)
    have h : jump n (bondMap p e) (p x) = jump n e x := by
      rw [jump,jump,← hp.endpt e he]
      change (if p x = p e.1 then step e.2 else 0) -
        (if p x = p (endpoint n e) then step e.2 else 0) = _
      simp only [p.injective.eq_iff]
    have a := hp.conjugates (w := [e]) (by simpa using he) x
    change p (Equiv.swap e.1 (endpoint n e) x) =
        Equiv.swap (bondMap p e).1 (endpoint n (bondMap p e)) (p x) at a
    rw [List.map_cons,score,score,h,← a,
      ih (fun _ a => hw _ (List.mem_cons_of_mem e a))]

def wordScore (n j : ℕ) (g : Loc → ℝ) (w : List Bond3) (x : Loc) :=
  score n g w ((execute n w)^[j] x)

theorem homogeneous_word (n k j : ℕ) (g : Loc → ℝ) (f : ℝ → ℝ)
    {x : Loc} (hx : x ∈ sites 3 n) :
    (∑ w ∈ words (bonds 3 n) k, f (wordScore n j g w x)) =
      ∑ w ∈ words (bonds 3 n) k, f (wordScore n j g w 0) := by
  obtain ⟨p,rfl,hp⟩ := move_origin hx
  have a := sum_reindex (words (bonds 3 n) k) (List.map (bondMap p))
    (List.map_injective_iff.mpr (bondMap p).injective)
    (fun _ h => map_mem_words hp h) (fun w => f (wordScore n j g w (p 0)))
  refine a.symm.trans (sum_congr rfl fun w hw => ?_)
  have b := (mem_words.mp hw).2
  unfold wordScore execute
  rw [← (hp.conjugates b).iterate_right j 0,translated_score hp b]

theorem wordScore_shift (n k j : ℕ) (g : Loc → ℝ) (f : ℝ → ℝ) :
    (∑ w ∈ words (bonds 3 n) k, f (wordScore n j g w 0)) =
      ∑ w ∈ words (bonds 3 n) k, f (score n g w 0) := by
  let A := sites 3 n
  let B := words (bonds 3 n) k
  have a (r : ℕ) :
      (A.card:ℝ) * ∑ w ∈ B, f (wordScore n r g w 0) =
        ∑ w ∈ B, ∑ x ∈ A, f (wordScore n r g w x) := by
    rw [sum_comm (s := B),sum_congr rfl
      (fun x hx => homogeneous_word n k r g f hx), sum_const,nsmul_eq_mul]
  apply mul_left_cancel₀ (show (A.card:ℝ) ≠ 0 by exact_mod_cast (sites_card_pos 3 n).ne')
  refine (a j).trans ((sum_congr rfl ?_).trans (a 0).symm)
  intro w hw
  exact sum_reindex A ((execute n w)^[j]) ((execute_inj n w).iterate _)
    (fun x hx => iterate_mem (execute_mem (mem_words.mp hw).2) hx j)
    (fun x => f (score n g w x))

theorem shifted_exponential {s : ℝ} (hs : 0 < s) (n j : ℕ) (g : Loc → ℝ) (hg : g 0 = 0) :
    Integrable (fun ω => exp (score n g (history s n ω) ((box s n ω)^[j] 0))) (law 3 s) ∧
    (∫ ω, exp (score n g (history s n ω) ((box s n ω)^[j] 0)) ∂law 3 s) =
      exp (s * logMoment g) := by
  simp_rw [box_word]
  apply word_series hs n (fun w => exp (wordScore n j g w 0)) (fun _ => (exp_pos _).le)
  intro k
  rw [wordScore_shift n k j g exp,word_exponential n g hg k (center_mem n)]

end PD3
