module

public import PD3.BandSmear

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

variable {e u : Bond3} {w : List Bond3} {x y : Loc} {M R : ℕ}

/-- Both directions contribute positively to traffic. -/
def traffic (n : ℕ) (d : Fin 3) (y : Loc) : List Bond3 → Loc → ℝ
  | [], _ => 0
  | e::w, x => |(PD3.jump n e x d:ℝ) * ind (e.1 = y)| +
      traffic n d y w (Equiv.swap e.1 (endpoint n e) x)

theorem visits_le (n : ℕ) (w : List Bond3) (x y : Loc) :
    |visits n d y w x| ≤ traffic n d y w x := by
  induction w generalizing x with
  | nil => simp [visits,traffic]
  | cons t v ih =>
    rw [visits,traffic]
    exact (abs_add_le ..).trans (add_le_add le_rfl (ih _))

theorem traffic_step (x y : Point 3 n) (u : Link 3 n) :
    |(PD3.jump n u.val x.val d:ℝ)*ind (u.val.1 = y.val)| =
    (ind (x = (bond u).x) + ind (x = (bond u).y)) * ind (u.val = (y.val,d)) := by
  have e : x = (bond u).x ↔ x.val = u.val.1 := Subtype.ext_iff
  have f : x = (bond u).y ↔ x.val = endpoint n u.val := Subtype.ext_iff
  by_cases a : u.val = (y.val,d)
  · have b : d = u.val.2 := congrArg Prod.snd a.symm
    have g : u.val.1 = y.val := congrArg Prod.fst a
    have h := ends_ne u.property
    rw [ind_true a,ind_true g,mul_one,mul_one]
    simp only [e,f,ind,PD3.jump,Pi.sub_apply]
    split_ifs <;> norm_num [step,b]
    grind
  exact le_antisymm ((cross_step d x y u).trans le_rfl) (by
    rw [ind_false a,mul_zero]; exact abs_nonneg _)

theorem traffic_sum (hw : ∀ e ∈ w, e ∈ bonds 3 n) (y : Point 3 n) :
    ∑ x : Point 3 n, traffic n d y.val w x.val = 2*rings (y.val,d) w := by
  induction w with
  | nil => simp [traffic,rings]
  | cons t v ih =>
    let u : Link 3 n := ⟨t,hw t (by simp)⟩
    let τ := Equiv.swap (bond u).x (bond u).y
    have e (x : Point 3 n) : Equiv.swap t.1 (endpoint n t) x.val = (τ x).val :=
      (spatial_swap u x).symm
    simp only [traffic,e]
    rw [sum_add_distrib,Equiv.sum_comp τ (fun x : Point 3 n => traffic n d y.val v x.val),
      ih (fun e h => hw _ (List.mem_cons_of_mem _ h)),rings,mul_add]
    have p (a : Point 3 n) : (∑ x, ind (x = a)) = 1 := by
      rw [sum_eq_single a]
      · exact ind_true rfl
      · exact fun _ _ h => ind_false h
      simp
    rw [sum_congr rfl (fun x _ => traffic_step d x y u),← sum_mul,sum_add_distrib,p,p,
      one_add_one_eq_two]


theorem undo_radius (he : e ∈ bonds 3 n) (x : Loc)
    (z : 2 * PD3.radius (Equiv.swap e.1 (endpoint n e) x) ≤ n) :
    PD3.radius x ≤ PD3.radius (Equiv.swap e.1 (endpoint n e) x) + PD3.radius (PD3.jump n e x) := by
  let τ := Equiv.swap e.1 (endpoint n e)
  have h := (local_step le_rfl e he _ (central z)).2
  rw [Equiv.swap_apply_self] at h
  have a := ends_ne he
  have t : PD3.jump n e (τ x) = -PD3.jump n e x := by
    by_cases i : x = e.1
    · simp [i,τ,PD3.jump,a,a.symm]
    by_cases j : x = endpoint n e
    · simp [j,τ,PD3.jump,a,a.symm]
    simp [τ,Equiv.swap_apply_of_ne_of_ne i j,PD3.jump,i,j]
  have u := congrArg PD3.radius h
  change PD3.radius x = PD3.radius (τ x + PD3.jump n e (τ x)) at u
  rw [t] at u
  exact u.le.trans ((radius_subadditive ..).trans_eq
    (by rw [PD3.radius_neg]))

theorem first_radius (he : e ∈ bonds 3 n) (x : Loc)
    (z : 2 * PD3.radius e.1 ≤ n) (h : PD3.jump n e x d ≠ 0) :
    PD3.radius x ≤ PD3.radius e.1 + PD3.radius (PD3.jump n e x) := by
  by_cases i : x = e.1
  · rw [i]; exact Nat.le_add_right ..
  have t : x = endpoint n e := by
    by_contra u
    exact h (by simp [PD3.jump,i,u])
  apply (undo_radius he x (by simpa [t] using z)).trans_eq
  rw [t,Equiv.swap_apply_right]

theorem traffic_near (hw : ∀ e ∈ w, e ∈ bonds 3 n)
    (z : 2 * (PD3.radius y + moves n w x) ≤ n)
    (h : traffic n d y w x ≠ 0) :
    PD3.radius x ≤ PD3.radius y + moves n w x := by
  induction w generalizing x with
  | nil => exact False.elim (h rfl)
  | cons t v ih =>
    have he := hw t (List.mem_cons_self ..)
    rw [moves] at z ⊢
    rw [traffic] at h
    by_cases a : traffic n d y v (Equiv.swap t.1 (endpoint n t) x) = 0
    · have b : t.1 = y := by
        by_contra u
        exact h (by rw [ind_false u,mul_zero,abs_zero,a,zero_add])
      have j : PD3.jump n t x d ≠ 0 := by
        intro e
        exact h (by rw [e,Int.cast_zero,zero_mul,abs_zero,a,zero_add])
      subst y
      have k := first_radius d he x (by omega) j
      omega
    have b := ih (fun t u => hw t (List.mem_cons_of_mem _ u)) (by omega) a
    have f := undo_radius he x (by omega)
    omega



theorem compare_visits (h : n ≤ m) (y : Loc) (p : 2*PD3.radius y ≤ n)
    (w : List Bond3) (x : Loc) (z : 2*(PD3.radius x + moves n (keep n w) x) ≤ n) :
    visits m d y w x = visits n d y (keep n w) x ∧
    traffic m d y w x = traffic n d y (keep n w) x := by
  induction w generalizing x with
  | nil => simp [keep,visits,traffic]
  | cons t v ih =>
    by_cases a : t ∈ bonds 3 n
    · have r : keep n (t::v) = t::keep n v := by simp [keep,a]
      rw [r,moves] at z
      have hi : interior n x := central (by omega)
      obtain ⟨u,g⟩ := local_step h t a x hi
      have q : PD3.radius (Equiv.swap t.1 (endpoint n t) x) ≤
          PD3.radius x + PD3.radius (PD3.jump n t x) := by
        rw [g]; exact radius_subadditive ..
      obtain ⟨l,b⟩ := ih (Equiv.swap t.1 (endpoint n t) x) (by omega)
      have e : (PD3.jump m t x d:ℝ)*ind (t.1 = y) =
          (PD3.jump n t x d:ℝ)*ind (t.1 = y) := by
        by_cases s : t.1 = y
        · subst y
          rw [PD3.jump,PD3.jump,interior.start (e := t) (central p),
            interior.start (e := t) (central (p.trans h))]
        rw [ind_false s,mul_zero,mul_zero]
      rw [r,visits,visits,traffic,traffic,u,l,b,e]
      exact ⟨rfl,rfl⟩
    have r : keep n (t::v) = keep n v := by simp [keep,a]
    rw [r] at z ⊢
    have q : t.1 ≠ y := fun k => a (interior.bond (k.symm ▸ central p))
    rw [visits,traffic,ind_false q,mul_zero,abs_zero,zero_add,zero_add,
      away_unchanged h t a x (central (by omega))]
    exact ih x z



theorem rings_keep (w : List Bond3) (p : u ∈ bonds 3 n) :
    rings u (keep n w) = rings u w := by
  induction w with
  | nil => rfl
  | cons e v ih =>
    by_cases h : e ∈ bonds 3 n
    · rw [show keep n (e::v) = e::keep n v by simp [keep,h],rings,rings,ih]
    have t : e ≠ u := by rintro rfl; exact h p
    rw [show keep n (e::v) = keep n v by simp [keep,h],rings,ind_false t,zero_add,ih]


end CurrentBand
end Gap

end PD3
