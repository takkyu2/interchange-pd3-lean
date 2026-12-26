module

public import PD3.Mass

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

/-- Every crossing of the positive seam still counts as a positive unit step. -/
def jump (n : ℕ) (e : Bond3) (x : Loc) : Loc :=
  (if x = e.1 then step e.2 else 0) - if x = endpoint n e then step e.2 else 0

def wordLift (n : ℕ) : List Bond3 → Loc → Loc
  | [], _ => 0
  | e::w, x => jump n e x + wordLift n w (Equiv.swap e.1 (endpoint n e) x)

def history (s : ℝ) (n : ℕ) : Ω → List Bond3 :=
  Period.ordered (bonds 3 n) (pieces s)

def lift (s : ℝ) (n : ℕ) (ω : Ω) := wordLift n (history s n ω)

/-- The same lookup table and the same permutation at every iteration. -/
def S (s : ℝ) (n : ℕ) (ω : Ω) (x : Loc) (k : ℕ) : Loc :=
  ∑ i ∈ range k, lift s n ω ((box s n ω)^[i] x)

def D (s : ℝ) (n : ℕ) (ω : Ω) (C : Finset Loc) : Loc :=
  ∑ x ∈ C, lift s n ω x

def W (s : ℝ) (n : ℕ) (ω : Ω) (C : Finset Loc) : Loc :=
  fun i => D s n ω C i / (side n : ℤ)

def energy (s : ℝ) (n : ℕ) (ω : Ω) (C : Finset Loc) : ℝ :=
  (D s n ω C 0 : ℝ) ^ 2 / V n

def Phi (s : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ C ∈ loops s n ω, energy s n ω C

def window (s a b : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ C ∈ (loops s n ω).filter (fun C => (C.card:ℝ) / Nm s n ∈ Set.Icc a b),
    energy s n ω C

def shortEnergy (s : ℝ) (n t : ℕ) (ω : Ω) : ℝ :=
  ∑ C ∈ (loops s n ω).filter (fun C => C.card ≤ t), energy s n ω C

theorem history_support (s : ℝ) (n : ℕ) (ω : Ω) :
    ∀ e ∈ history s n ω, e ∈ bonds 3 n := Period.ordered_support _ _ _

theorem box_word (s : ℝ) (n : ℕ) (ω : Ω) :
    box s n ω = Period.transact (endpoint n) (history s n ω) :=
  funext (Period.torus_action s n ω)

theorem ends_ne {n : ℕ} {e : Bond3} (he : e ∈ bonds 3 n) :
    e.1 ≠ endpoint n e := by
  have h := advances he
  intro eq
  have := congrFun eq e.2
  omega

theorem swap_mem {n : ℕ} {e : Bond3} (he : e ∈ bonds 3 n) (x : Loc)
    (hx : x ∈ sites 3 n) : Equiv.swap e.1 (endpoint n e) x ∈ sites 3 n := by
  by_cases h : x = e.1
  · simpa [h] using lands he
  by_cases h' : x = endpoint n e
  · simpa [h'] using bonds_mem.mp he
  rwa [Equiv.swap_apply_of_ne_of_ne h h']

theorem jump_mod {n : ℕ} {e : Bond3} (he : e ∈ bonds 3 n) (x : Loc) (i : Fin 3) :
    (side n : ℤ) ∣ jump n e x i + x i - Equiv.swap e.1 (endpoint n e) x i := by
  have h : (side n : ℤ) ∣ step e.2 i + e.1 i - endpoint n e i := by
    by_cases a : i = e.2
    · subst i
      simp only [step, ↓reduceIte]
      rcases advances he with h|h
      · rw [show (1:ℤ)+e.1 e.2 - endpoint n e e.2 = 0 by omega]; exact dvd_zero _
      rw [show (1:ℤ)+e.1 e.2 - endpoint n e e.2 = side n by unfold side; omega]
    simp [step,endpoint,a]
  have ne := ends_ne he
  by_cases a : x = e.1
  · simpa [a,jump,ne] using h
  by_cases b : x = endpoint n e
  · simp [jump,b,ne.symm]
    rw [show -step e.2 i + endpoint n e i - e.1 i =
      -(step e.2 i + e.1 i - endpoint n e i) by ring]
    exact dvd_neg.mpr h
  simp [jump,a,b,Equiv.swap_apply_of_ne_of_ne a b]

theorem word_mod (n : ℕ) (w : List Bond3) (hw : ∀ e ∈ w, e ∈ bonds 3 n)
    (x : Loc) (i : Fin 3) :
    (side n : ℤ) ∣ wordLift n w x i + x i - Period.transact (endpoint n) w x i := by
  induction w generalizing x with
  | nil => simp [wordLift,Period.transact]
  | cons e w ih =>
    let y := Equiv.swap e.1 (endpoint n e) x
    have a := jump_mod (hw e (by simp)) x i
    have b := ih (fun z hz => hw z (by simp [hz])) y
    refine (dvd_add a b).trans ?_
    apply dvd_of_eq
    change _ + _ = (jump n e x i + wordLift n w y i) + x i -
      Period.transact (endpoint n) w y i
    change jump n e x i + x i - y i + _ = _
    ring

theorem S_mod (s : ℝ) (n : ℕ) (ω : Ω) (x : Loc) (k : ℕ) (i : Fin 3) :
    (side n : ℤ) ∣ S s n ω x k i + x i - (box s n ω)^[k] x i := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    have a : (side n : ℤ) ∣ lift s n ω ((box s n ω)^[k] x) i + (box s n ω)^[k] x i -
        box s n ω ((box s n ω)^[k] x) i := by
      rw [box_word s n ω]
      exact word_mod _ _ (history_support s n ω) _ _
    rw [iterate_succ_apply',S,sum_range_succ,Pi.add_apply]
    unfold S at ih
    exact (dvd_add ih a).trans (dvd_of_eq (by ring))

theorem endpoint_lift (s : ℝ) (n : ℕ) (ω : Ω) {x : Loc} (hx : x ∈ sites 3 n) :
    S s n ω x (orbitIn (sites 3 n) (box s n ω) x).card =
      D s n ω (orbitIn (sites 3 n) (box s n ω) x) :=
  lap_sum (box_inj ..) (box_mem s n ω) hx _

theorem winding (s : ℝ) (n : ℕ) (ω : Ω) {C : Finset Loc} (hc : C ∈ loops s n ω)
    (i : Fin 3) : (side n : ℤ) * W s n ω C i = D s n ω C i := by
  apply Int.mul_ediv_cancel'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  have a := S_mod s n ω x (orbitIn (sites 3 n) (box s n ω) x).card i
  rwa [first_lap (box_inj ..) (box_mem s n ω) hx,add_sub_cancel_right,
    endpoint_lift s n ω hx] at a

theorem word_center (n : ℕ) (w : List Bond3) (hw : ∀ e ∈ w, e ∈ bonds 3 n) :
    ∑ x ∈ sites 3 n, wordLift n w x = 0 := by
  induction w with
  | nil => simp [wordLift]
  | cons e w ih =>
    have he := hw e (by simp)
    let τ := Equiv.swap e.1 (endpoint n e)
    have b : ∑ x ∈ sites 3 n, wordLift n w (τ x) = ∑ x ∈ sites 3 n, wordLift n w x :=
      sum_bij (fun x _ => τ x) (swap_mem he) (fun _ _ _ _ h => τ.injective h)
        (fun x hx => ⟨τ x,swap_mem he x hx,Equiv.swap_apply_self ..⟩) (fun _ _ => rfl)
    simp only [wordLift,sum_add_distrib]
    rw [b,ih (fun a ha => hw a (by simp [ha])),add_zero]
    simp [jump,sum_sub_distrib,bonds_mem.mp he,lands he]

theorem total_D (s : ℝ) (n : ℕ) (ω : Ω) :
    ∑ C ∈ loops s n ω, D s n ω C = 0 :=
  (regroup (box_inj ..) (box_mem s n ω) (lift s n ω)).trans
    (word_center _ _ (history_support s n ω))

theorem total_S (s : ℝ) (n : ℕ) (ω : Ω) (k : ℕ) :
    ∑ x ∈ sites 3 n, S s n ω x k = 0 := by
  unfold S
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  refine Eq.trans ?_ (word_center _ _ (history_support s n ω))
  have hi := (box_inj s n ω).iterate i
  have e : (sites 3 n).image ((box s n ω)^[i]) = sites 3 n := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun _ hx => iterate_mem (box_mem s n ω) hx i
    rw [card_image_of_injective _ hi]
  exact (sum_image (f := lift s n ω) hi.injOn).symm.trans
    (congrArg (fun A => ∑ x ∈ A, lift s n ω x) e)

theorem history_measurable {Y : Type*} [MeasurableSpace Y] (s : ℝ) (n : ℕ)
    (f : List Bond3 → Y) : Measurable (fun ω => f (history s n ω)) := by
  intro A _
  change MeasurableSet {ω | f (history s n ω) ∈ A}
  rw [word_event _ (fun w => f w ∈ A)]
  exact MeasurableSet.iUnion fun _ => Period.measurable_ordered ..

theorem measurable_energy (s : ℝ) (n : ℕ) (C : Finset Loc) :
    Measurable (fun ω => energy s n ω C) :=
  history_measurable s n (fun w => (((∑ x ∈ C, wordLift n w x) 0 : ℤ) : ℝ) ^ 2 / V n)

theorem loops_word (s : ℝ) (n : ℕ) (ω : Ω) :
    loops s n ω = cycles (sites 3 n) (Period.transact (endpoint n) (history s n ω)) := by
  rw [loops,box_word]

theorem measurable_obs {Y : Type*} [MeasurableSpace Y] (s : ℝ) (n : ℕ)
    (f : Finset (Finset Loc) → (Loc → Loc) → (Loc → Loc) → Y) :
    Measurable (fun ω => f (loops s n ω) (box s n ω) (lift s n ω)) := by
  simp_rw [loops_word,box_word]
  exact history_measurable s n (fun w => f (cycles (sites 3 n)
    (Period.transact (endpoint n) w)) (Period.transact (endpoint n) w) (wordLift n w))

theorem measurable_total (s : ℝ) (n : ℕ) (p : Finset Loc → Prop) [DecidablePred p] :
    Measurable (fun ω => ∑ C ∈ (loops s n ω).filter p, energy s n ω C) :=
  measurable_obs s n fun cs _ g =>
    ∑ C ∈ cs.filter p, (((∑ x ∈ C, g x) 0 : ℤ) : ℝ) ^ 2 / V n

theorem measurable_Phi (s : ℝ) (n : ℕ) : Measurable (Phi s n) := by
  change Measurable (fun ω => ∑ C ∈ loops s n ω, energy s n ω C)
  simpa using measurable_total s n (fun _ => True)

end PD3
