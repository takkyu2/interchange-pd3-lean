module

public import PD3.RootShift

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

def mirror (n : ℕ) (x : Loc) : Loc := fun d => lo n + hi n - x d

theorem mirror_twice (n : ℕ) (x : Loc) : mirror n (mirror n x) = x := by
  ext d
  simp [mirror]

theorem mirror_mem {n : ℕ} {x : Loc} (hx : x ∈ sites 3 n) : mirror n x ∈ sites 3 n := by
  apply sites_mem.mpr
  intro d
  have := sites_mem.mp hx d
  unfold mirror
  omega

def mirrorEdge (n : ℕ) (e : Bond3) :=
  if e ∈ bonds 3 n then (mirror n (endpoint n e),e.2) else e

theorem mirror_edge_mem {n : ℕ} {e : Bond3} (he : e ∈ bonds 3 n) :
    mirrorEdge n e ∈ bonds 3 n := by
  rw [mirrorEdge,ite_eq_left he,bonds_mem]
  exact mirror_mem (lands he)

theorem mirror_ends {n : ℕ} {e : Bond3} (he : e ∈ bonds 3 n) :
    endpoint n (mirrorEdge n e) = mirror n e.1 := by
  rw [mirrorEdge,ite_eq_left he]
  ext d
  have := sites_mem.mp (bonds_mem.mp he) e.2
  by_cases hd : d = e.2
  · subst d
    simp only [endpoint,mirror,nextCoord,↓reduceIte]
    split_ifs <;> omega
  simp [endpoint,mirror,hd]

theorem mirrorEdge_inj (n : ℕ) : Injective (mirrorEdge n) := by
  apply Involutive.injective
  intro e
  by_cases he : e ∈ bonds 3 n
  · rw [mirrorEdge,ite_eq_left (mirror_edge_mem he),mirror_ends he,
      mirror_twice,mirrorEdge,ite_eq_left he]
  simp [mirrorEdge,he]

/-- Center inversion, built on all sides including even physical side lengths. -/
theorem inversion (n : ℕ) : ∃ (p : Loc → Loc) (q : Bond3 → Bond3),
    Injective p ∧ p 0 = 0 ∧ Injective q ∧ ∀ e ∈ bonds 3 n,
      q e ∈ bonds 3 n ∧ (q e).1 = p (endpoint n e) ∧ endpoint n (q e) = p e.1 ∧ (q e).2 = e.2 := by
  obtain ⟨r,hr,a⟩ := move_origin (mirror_mem (center_mem n))
  refine ⟨mirror n ∘ r, mirrorEdge n ∘ bondMap r,
    (show Involutive (mirror n) from mirror_twice n).injective.comp r.injective,?_,
    (mirrorEdge_inj n).comp (bondMap r).injective,?_⟩
  · simp [hr,mirror_twice]
  intro e he
  have h := (a.mem_bonds e).mpr he
  refine ⟨mirror_edge_mem h,?_,mirror_ends h,?_⟩
  · rw [comp_apply,mirrorEdge,ite_eq_left h,comp_apply,a.endpt e he]
  · rw [comp_apply,mirrorEdge,ite_eq_left h]
    rfl

variable {n : ℕ} {p : Loc → Loc} {q : Bond3 → Bond3}

theorem flip_action (ip : Injective p)
    (hp : ∀ e ∈ bonds 3 n, q e ∈ bonds 3 n ∧ (q e).1 = p (endpoint n e) ∧
      endpoint n (q e) = p e.1 ∧ (q e).2 = e.2)
    {w : List Bond3} (hw : ∀ e ∈ w, e ∈ bonds 3 n) (x : Loc) :
    execute n (w.map q) (p x) = p (execute n w x) ∧
      wordLift n (w.map q) (p x) = -wordLift n w x := by
  induction w generalizing x with
  | nil => exact ⟨rfl,(neg_zero.trans rfl).symm⟩
  | cons e w ih =>
    obtain ⟨_,a,b,c⟩ := hp e (hw _ (List.mem_cons_self ..))
    let y := Equiv.swap e.1 (endpoint n e) x
    have m : Equiv.swap (q e).1 (endpoint n (q e)) (p x) = p y := by
      rw [a,b,Equiv.swap_comm]
      simp only [y,Equiv.swap_apply_def,ip.eq_iff,apply_ite p]
    have j : jump n (q e) (p x) = -jump n e x := by
      simp only [jump,a,b,c,ip.eq_iff,neg_sub]
    obtain ⟨r,t⟩ := ih (fun _ h => hw _ (List.mem_cons_of_mem e h)) y
    rw [List.map_cons,wordLift,wordLift,m,j,t]
    refine ⟨?_,by unfold y; abel⟩
    change execute n (w.map q) (Equiv.swap (q e).1 (endpoint n (q e)) (p x)) = _
    rw [m]
    exact r

def traceWord (n : ℕ) (w : List Bond3) (k : ℕ) :=
  ∑ j ∈ range k, wordLift n w ((execute n w)^[j] 0)

theorem trace_history (s : ℝ) (n : ℕ) (ω : Ω) :
    traceWord n (history s n ω) = S s n ω 0 := by
  ext k d
  rw [S,box_word]
  rfl

theorem reflection_sum (n t k : ℕ) (F : (ℕ → Loc) → ℝ) (odd : ∀ x, F (-x) = -F x) :
    ∑ w ∈ words (bonds 3 n) k, (if Long (execute n w) 0 t then F (traceWord n w) else 0) = 0 := by
  obtain ⟨p,q,ip,a,iq,h⟩ := inversion n
  let G := fun w => if Long (execute n w) 0 t then F (traceWord n w) else 0
  let A := words (bonds 3 n) k
  have b (w) (hw : w ∈ A) : w.map q ∈ A := by
    rw [mem_words]
    refine ⟨by simp [(mem_words.mp hw).1],?_⟩
    intro e he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    exact (h z ((mem_words.mp hw).2 z hz)).1
  have c (w) (hw : w ∈ A) : G (w.map q) = -G w := by
    have d := flip_action ip h (mem_words.mp hw).2
    have e : Semiconj p (execute n w) (execute n (w.map q)) := fun x => (d x).1.symm
    have it (j) : (execute n (w.map q))^[j] 0 = p ((execute n w)^[j] 0) := by
      simpa only [a] using (e.iterate_right j 0).symm
    have l : Long (execute n (w.map q)) 0 t ↔ Long (execute n w) 0 t := by
      have r (x) : p x ≠ 0 ↔ x ≠ 0 := by
        simpa only [a] using (not_congr (ip.eq_iff (a := x) (b := 0)))
      simp only [Long,it,r]
    have z : traceWord n (w.map q) = -traceWord n w := by
      funext j
      simp only [traceWord,it,fun x => (d x).2,sum_neg_distrib,Pi.neg_apply]
    unfold G
    by_cases v : Long (execute n w) 0 t <;> simp [l,z,odd,v]
  have a' := sum_reindex A (List.map q) (List.map_injective_iff.mpr iq) b G
  rw [sum_congr rfl c,sum_neg_distrib] at a'
  change ∑ w ∈ A, G w = 0
  linarith

def surviving (s : ℝ) (n t : ℕ) : Set Ω := {ω | Long (box s n ω) 0 t}

theorem surviving_meas (s : ℝ) (n t : ℕ) : MeasurableSet (surviving s n t) :=
  measurable_long (measurable_box s n) 0 t

theorem odd_integral {s : ℝ} (hs : 0 < s) (n t : ℕ) (F : (ℕ → Loc) → ℝ)
    (odd : ∀ x, F (-x) = -F x)
    (hi : Integrable (fun ω => F (S s n ω 0)) (law 3 s)) :
    (∫ ω in surviving s n t, F (S s n ω 0) ∂law 3 s) = 0 := by
  let f := fun w => if Long (execute n w) 0 t then F (traceWord n w) else 0
  have e : (surviving s n t).indicator (fun ω => F (S s n ω 0)) =
      fun ω => f (history s n ω) := by
    funext ω
    simp [f,Set.indicator,surviving,trace_history,execute,box_word]
  rw [← integral_indicator (surviving_meas s n t),e]
  have i := hi.indicator (surviving_meas s n t)
  rw [e] at i
  have d : Pairwise (Disjoint on block s n) := by
    intro a b h
    exact Set.disjoint_left.mpr fun _ r q => h (r.symm.trans q)
  have a := hasSum_integral_iUnion (block_measurable s n) d (i.integrableOn)
  have all : (⋃ k, block s n k) = Set.univ := by ext; simp [block]
  rw [all,setIntegral_univ] at a
  refine a.unique (hasSum_zero.congr_fun fun k => ?_)
  rw [(block_integral hs n k f).2]
  unfold f
  rw [reflection_sum _ _ _ _ odd,mul_zero]

end PD3
