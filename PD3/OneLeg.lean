module

public import PD3.WordSeries

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real

/-- Shift the positively oriented bond by one site in its own direction. -/
def forward (n : ℕ) (e : Bond3) : Bond3 := (endpoint n e,e.2)

theorem forward_inj (n : ℕ) : Set.InjOn (forward n) ↑(bonds 3 n) := by
  rintro ⟨x,i⟩ hx ⟨y,j⟩ hy h
  change (endpoint n (x,i),i) = (endpoint n (y,j),j) at h
  obtain ⟨e,rfl⟩ := Prod.mk.inj h
  suffices x = y by rw [this]
  funext z
  have q := congrFun e z
  by_cases a : z = i
  · subst z
    have ax : lo n ≤ x i ∧ x i ≤ hi n := sites_mem.mp (bonds_mem.mp hx) i
    have ay : lo n ≤ y i ∧ y i ≤ hi n := sites_mem.mp (bonds_mem.mp hy) i
    simp only [endpoint,nextCoord,↓reduceIte] at q
    split_ifs at q <;> omega
  simpa [endpoint,a] using q

theorem forward_sum (n : ℕ) (f : Bond3 → ℝ) :
    ∑ e ∈ bonds 3 n, f (forward n e) = ∑ e ∈ bonds 3 n, f e := by
  have e : (bonds 3 n).image (forward n) = bonds 3 n := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun _ h => bonds_mem.mpr (lands h)
    rw [card_image_of_injOn (forward_inj n)]
  rw [← sum_image (f := f) (forward_inj n),e]

theorem jump_sum (n : ℕ) {x : Loc} (hx : x ∈ sites 3 n) (g : Loc → ℝ) (h : g 0 = 0) :
    ∑ e ∈ bonds 3 n, g (jump n e x) = ∑ i : Fin 3, (g (step i) + g (-step i)) := by
  let f := fun (v : Loc → ℝ) (e : Bond3) => if x = e.1 then v (step e.2) else 0
  have a (v : Loc → ℝ) : ∑ e ∈ bonds 3 n, f v e = ∑ i : Fin 3, v (step i) := by
    rw [bonds,sum_product,sum_comm]
    simp [f,hx]
  have p (e) (he : e ∈ bonds 3 n) :
      g (jump n e x) = f g e + f (fun z => g (-z)) (forward n e) := by
    by_cases b : x = e.1
    · simp [jump,b,ends_ne he,f,forward]
    by_cases c : x = endpoint n e
    · simp [jump,c,(ends_ne he).symm,f,forward]
    simp [jump,b,c,f,forward,h]
  rw [sum_congr rfl p,sum_add_distrib,forward_sum,a g,a (fun z => g (-z)),sum_add_distrib]

def score (n : ℕ) (g : Loc → ℝ) : List Bond3 → Loc → ℝ
  | [], _ => 0
  | e::w, x => g (jump n e x) + score n g w (Equiv.swap e.1 (endpoint n e) x)

def logMoment (g : Loc → ℝ) : ℝ :=
  ∑ i : Fin 3, (exp (g (step i)) - 1 + (exp (g (-step i)) - 1))

theorem word_exponential (n : ℕ) (g : Loc → ℝ) (h : g 0 = 0) (k : ℕ)
    {x : Loc} (hx : x ∈ sites 3 n) :
    ∑ w ∈ words (bonds 3 n) k, exp (score n g w x) =
      (((bonds 3 n).card:ℝ) + logMoment g) ^ k := by
  induction k generalizing x with
  | zero => simp [words,score]
  | succ k ih =>
    let m := (((bonds 3 n).card:ℝ) + logMoment g)
    have b := jump_sum n hx (fun z => exp (g z) - 1) (by simp [h])
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at b
    have b' : ∑ e ∈ bonds 3 n, exp (g (jump n e x)) = m :=
      (sub_eq_iff_eq_add'.mp b)
    rw [sum_words,pow_succ']
    simp only [score,exp_add,← mul_sum]
    rw [sum_congr rfl (fun e he => congrArg (exp (g (jump n e x)) * ·)
      (ih (swap_mem he x hx))),← sum_mul,b']

/-- The clocks give the exact compound Poisson formula for the six directed
moves of one tagged particle, without refreshing on later periods. -/
theorem score_exponential {s : ℝ} (hs : 0 < s) (n : ℕ) (g : Loc → ℝ) (h : g 0 = 0)
    {x : Loc} (hx : x ∈ sites 3 n) :
    Integrable (fun ω => exp (score n g (history s n ω) x)) (law 3 s) ∧
    (∫ ω, exp (score n g (history s n ω) x) ∂law 3 s) = exp (s * logMoment g) :=
  word_series hs n _ (fun _ => (exp_pos _).le) _ (fun k => word_exponential n g h k hx)

theorem score_linear (n : ℕ) (u : ℝ) (i : Fin 3) (w : List Bond3) (x : Loc) :
    score n (fun z => u * (z i:ℝ)) w x = u * (wordLift n w x i:ℝ) := by
  induction w generalizing x with
  | nil => simp [score,wordLift]
  | cons e w ih => simp [score,wordLift,ih,mul_add]

theorem leg_mgf {s : ℝ} (hs : 0 < s) (n : ℕ) (i : Fin 3) (u : ℝ)
    {x : Loc} (hx : x ∈ sites 3 n) :
    Integrable (fun ω => exp (u * (lift s n ω x i:ℝ))) (law 3 s) ∧
    (∫ ω, exp (u * (lift s n ω x i:ℝ)) ∂law 3 s) =
      exp (s * (exp u + exp (-u) - 2)) := by
  have a := score_exponential hs n (fun z => u * (z i:ℝ)) (by simp) hx
  have b : logMoment (fun z => u * (z i:ℝ)) = exp u + exp (-u) - 2 := by
    rw [logMoment,Finset.sum_eq_single i]
    · simp [step]; ring
    · intro j _ h
      simp [step,Ne.symm h]
    simp
  simp_rw [score_linear,b] at a
  exact a

def expBound (s : ℝ) : ℝ := 2 * exp (s * (exp 1 + exp (-1) - 2))

theorem leg_exp_abs {s : ℝ} (hs : 0 < s) (n : ℕ) (i : Fin 3)
    {x : Loc} (hx : x ∈ sites 3 n) :
    Integrable (fun ω => exp |(lift s n ω x i:ℝ)|) (law 3 s) ∧
    (∫ ω, exp |(lift s n ω x i:ℝ)| ∂law 3 s) ≤ expBound s := by
  obtain ⟨a,p⟩ := leg_mgf hs n i 1 hx
  obtain ⟨b,q⟩ := leg_mgf hs n i (-1) hx
  simp only [one_mul,neg_mul,neg_neg] at a p b q
  have m : Measurable (fun ω => exp |(lift s n ω x i:ℝ)|) :=
    history_measurable s n (fun w => exp |(wordLift n w x i:ℝ)|)
  have h (ω : Ω) : exp |(lift s n ω x i:ℝ)| ≤
      exp (lift s n ω x i:ℝ) + exp (-(lift s n ω x i:ℝ)) := by
    rw [abs_eq_max_neg]
    rcases le_total (lift s n ω x i:ℝ) (-(lift s n ω x i:ℝ)) with e|e
    · rw [max_eq_right e]; exact le_add_of_nonneg_left (exp_pos _).le
    rw [max_eq_left e]; exact le_add_of_nonneg_right (exp_pos _).le
  have r := (a.add b).mono' m.aestronglyMeasurable (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]; exact h ω)
  refine ⟨r,(integral_mono r (a.add b) h).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add a b,p,q,add_comm (exp (-1)),expBound,two_mul]

end PD3
