module

public import PD3.Travel

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

/-- All word comparisons use the original clocks, even in case of tied times. -/
def keep (n : ℕ) (w : List Bond3) := w.filter fun e => decide (e ∈ bonds 3 n)

theorem box_inclusion {m n : ℕ} (h : n ≤ m) :
    lo m ≤ lo n ∧ hi n ≤ hi m := by
  unfold hi lo
  omega

theorem nested_bonds {m n : ℕ} (h : n ≤ m) : bonds 3 n ⊆ bonds 3 m := by
  intro e he
  apply bonds_mem.mpr
  apply sites_mem.mpr
  intro i
  obtain ⟨l,r⟩ := box_inclusion h
  obtain ⟨a,b⟩ := sites_mem.mp (bonds_mem.mp he) i
  exact ⟨l.trans a,b.trans r⟩

theorem keep_history {m n : ℕ} (h : n ≤ m) (s : ℝ) (ω : Ω) :
    keep n (history s m ω) = history s n ω := by
  simp only [keep,history,Period.ordered,List.filter_flatMap,Slots.edgeWord,List.filter_map,
    Function.comp_def,filter_word (nested_bonds h)]

theorem central {n : ℕ} {x : Loc} (h : 2 * radius x ≤ n) : interior n x := by
  intro i
  have := le_radius x i
  unfold hi lo
  omega

theorem away_unchanged {m n : ℕ} (h : n ≤ m) (e : Bond3) (he : e ∉ bonds 3 n)
    (x : Loc) (hx : interior n x) : Equiv.swap e.1 (endpoint m e) x = x := by
  apply Equiv.swap_apply_of_ne_of_ne
  · rintro rfl
    exact he (interior.bond hx)
  rintro rfl
  have a : interior m (endpoint m e) := by
    intro i
    obtain ⟨l,r⟩ := box_inclusion h
    exact ⟨l.trans_lt (hx i).1,(hx i).2.trans_le r⟩
  rw [interior.finish a] at hx
  apply he
  apply bonds_mem.mpr
  apply sites_mem.mpr
  intro i
  specialize hx i
  simp only [tip,Pi.add_apply,step] at hx
  split at hx <;> omega

theorem local_step {m n : ℕ} (h : n ≤ m) (e : Bond3) (he : e ∈ bonds 3 n)
    (x : Loc) (hx : interior n x) : Equiv.swap e.1 (endpoint m e) x =
      Equiv.swap e.1 (endpoint n e) x ∧ Equiv.swap e.1 (endpoint n e) x = x + jump n e x := by
  have hm : interior m x := fun i =>
    ⟨(box_inclusion h).1.trans_lt (hx i).1,(hx i).2.trans_le (box_inclusion h).2⟩
  have hn := ends_ne he
  by_cases a : x = e.1
  · subst x
    have am := interior.start (e := e) hm
    have an := interior.start (e := e) hx
    rw [am,← an,Equiv.swap_apply_left,jump]
    simpa only [hn,↓reduceIte,sub_zero,true_and] using! an
  by_cases b : x = endpoint n e
  · subst x
    have an := interior.finish hx
    have am : endpoint m e = tip e := by
      funext i
      have d := sites_mem.mp (bonds_mem.mp he) e.2
      have u : e.1 e.2 ≠ hi n := by
        intro heq
        have q := (hx e.2).1
        simp [endpoint,heq,nextCoord] at q
      have v : e.1 e.2 ≠ hi m := by have := (box_inclusion h).2; omega
      by_cases c : i = e.2 <;> simp [endpoint,tip,c,nextCoord,v,step]
    rw [am,← an,Equiv.swap_apply_right,jump]
    simp only [a,↓reduceIte,zero_sub,true_and]
    rw [an,tip]
    abel
  have c : x ≠ endpoint m e := by
    intro eq
    have am := interior.finish (e := e) (eq ▸ hm)
    have v : e.1 e.2 ≠ hi n := by
      intro eq'
      have q := (hx e.2).2
      rw [eq,am] at q
      simp [tip,step,eq'] at q
    have an : endpoint n e = tip e := by
      funext i
      by_cases c : i = e.2 <;> simp [endpoint,tip,c,nextCoord,v,step]
    exact b (eq.trans (am.trans an.symm))
  simp [Equiv.swap_apply_of_ne_of_ne a b,Equiv.swap_apply_of_ne_of_ne a c,jump,a,b]

theorem compare_word {n m : ℕ} (h : n ≤ m) (w : List Bond3) (x : Loc)
    (hx : 2*(radius x + moves n (keep n w) x) ≤ n) :
    execute m w x = execute n (keep n w) x ∧
      execute n (keep n w) x = x + wordLift n (keep n w) x := by
  induction w generalizing x with
  | nil => simp [execute,Period.transact,keep,wordLift]
  | cons e w ih =>
    have hi : interior n x := central (by omega)
    by_cases he : e ∈ bonds 3 n
    · have k : keep n (e::w) = e::keep n w := by simp [keep,he]
      rw [k,moves] at hx
      rw [k,wordLift]
      obtain ⟨a,b⟩ := local_step h e he x hi
      let y := Equiv.swap e.1 (endpoint n e) x
      have ry : radius y ≤ radius x + radius (jump n e x) := by
        rw [show y = _ from b]; exact radius_subadditive ..
      obtain ⟨u,v⟩ := ih y (by unfold y at *; omega)
      change execute m w (Equiv.swap e.1 (endpoint m e) x) = execute n (keep n w) y ∧
        execute n (keep n w) y = x + (jump n e x + wordLift n (keep n w) y)
      rw [a,← add_assoc,← b]
      exact ⟨u,v⟩
    have k : keep n (e::w) = keep n w := by simp [keep,he]
    rw [k] at hx ⊢
    change execute m w (Equiv.swap e.1 (endpoint m e) x) = _ ∧ _
    rw [away_unchanged h e he x hi]
    exact ih x hx

theorem leg_confined {s : ℝ} {ω : Ω} {n : ℕ} {x : Loc}
    (h : 2*(radius x + moves n (history s n ω) x) ≤ n) :
    lattice s ω x = box s n ω x ∧ box s n ω x = x + lift s n ω x := by
  have e {m : ℕ} (hn : n ≤ m) :
      box s m ω x = box s n ω x ∧ box s n ω x = x + lift s n ω x := by
    have a := compare_word hn (history s m ω) x (by rwa [keep_history hn])
    rw [keep_history hn] at a
    simp_rw [box_word]
    exact a
  exact ⟨eq_lattice_of_eventually ((eventually_ge_atTop n).mono fun m hm => (e hm).1),
    (e le_rfl).2⟩

theorem confined {s : ℝ} {ω : Ω} {n k : ℕ} (h : 2 * travel s n k ω ≤ n) :
    (box s n ω)^[k] 0 = (lattice s ω)^[k] 0 ∧ S s n ω 0 k = (lattice s ω)^[k] 0 := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [travel_succ] at h
    obtain ⟨a,b⟩ := ih (by omega)
    have r : radius ((box s n ω)^[k] 0) ≤ travel s n k ω := by
      rw [a,← b]; exact radius_S ..
    have ht : 2 * (radius ((box s n ω)^[k] 0) + legMoves s n ω k) ≤ n := by omega
    obtain ⟨d,e⟩ := leg_confined (s := s) (ω := ω) ht
    rw [iterate_succ_apply',iterate_succ_apply',← a,d,S,sum_range_succ]
    exact ⟨rfl,by rw [e,← show S s n ω 0 k = (box s n ω)^[k] 0 from b.trans a.symm]; rfl⟩

theorem coupled_long {s : ℝ} {ω : Ω} {n k : ℕ} (h : 2 * travel s n k ω ≤ n) :
    Long (box s n ω) 0 k ↔ Long (lattice s ω) 0 k := by
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have a := confined (Nat.le_trans (Nat.mul_le_mul_left 2
    (travel_mono s n ω (show j+1 ≤ k from hj))) h)
  rw [a.1]

end PD3
