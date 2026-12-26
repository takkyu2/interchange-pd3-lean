module

public import PD3.AllCenters

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j r H : ℕ} (C : Chart 3 N G)


omit [Fintype X] [DecidableEq X] in
theorem segment_inj (π : X → X) (x : X) (Z : X → Prop) (n : ℕ)
    (h : Z (π^[n] x)) (m : ∀ k < n, ¬Z (π^[k] x)) :
    Set.InjOn (fun k => π^[k] x) (↑(range n) : Set ℕ) := by
  have a (i j : ℕ) (g : i < j) (d : j < n) (e : π^[i] x = π^[j] x) : False := by
    apply m (n-j+i) (by omega)
    rw [iterate_add_apply,e,← iterate_add_apply,Nat.sub_add_cancel d.le]
    exact h
  intro i hi j hj e
  rcases lt_trichotomy i j with l|l|l
  · exact (a i j l (mem_range.mp hj) e).elim
  · exact l
  exact (a j i l (mem_range.mp hi) e.symm).elim

omit [DecidableEq X] [Fintype X] in
theorem segment_var (π : X → X) (f : X → ℝ) (x : X) (n : ℕ) :
    |f (π^[n] x) - f x| ≤ ∑ k ∈ range n, |f (π (π^[k] x)) - f (π^[k] x)| := by
  let g := fun k => f (π^[k] x)
  change |g n - g 0| ≤ _
  rw [← sum_range_sub g]
  simpa only [g,iterate_succ_apply'] using
    (abs_sum_le_sum_abs (fun i => g (i+1) - g i) (range n))

omit [DecidableEq X] in
theorem first_zero (π : X → X) (f : X → ℝ) (x : X)
    (e : ∃ n : ℕ, f (π^[n] x) = 0) :
    |f x| ≤ ∑ y, |f (π y) - f y| := by
  let n := Nat.find e
  have a := segment_var π f x n
  have b : f (π^[n] x) = 0 := Nat.find_spec e
  rw [b,zero_sub,abs_neg] at a
  have i := segment_inj π x (fun z => f z = 0) n b (fun _ l => Nat.find_min e l)
  refine a.trans ?_
  rw [← sum_image (f := fun y => |f (π y) - f y|) i]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)

theorem value_bound (B J : ℕ) (O : Finset X) (f : X → ℝ) {M : ℝ}
    (b : ∀ x, |f x| ≤ M) (v : Coord 3) : |C.value B O f J v| ≤ M := by
  induction J generalizing v with
  | zero => rw [Chart.value]; exact b _
  | succ J ih =>
    rw [Chart.value,slide,← sub_zero (avg _ _),abs_sub_comm]
    apply avg_bound (nonempty_cube _ _)
    intro z _
    rw [zero_sub,abs_neg]
    exact ih _

omit [DecidableEq X] in
theorem gate_sum (π : X → X) (i : Injective π) (U : Finset X)
    (f cost : X → ℝ) (v : ℝ) (d : ℕ) (c : ∀ x, 0 ≤ cost x)
    (t : ∀ x ∈ U, ∃ k ≤ d, |f (π^[k] x) - v| ≤ cost (π^[k] x)) :
    ∑ x ∈ U, |f x - v| ≤ ((d:ℝ)+1) *
      ((∑ x, |f (π x) - f x|) + ∑ x, cost x) := by
  let a := fun x => |f (π x) - f x| + cost x
  have p (x) : 0 ≤ a x := add_nonneg (abs_nonneg _) (c x)
  have l (x) (hx : x ∈ U) : |f x-v| ≤ ∑ j ∈ range (d+1), a (π^[j] x) := by
    obtain ⟨k,hk,e⟩ := t x hx
    have y := segment_var π f x k
    rw [abs_sub_comm] at y
    refine (abs_sub_le _ (f (π^[k] x)) _).trans ((add_le_add y e).trans ?_)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
      (fun _ _ _ => p _))
    unfold a
    rw [sum_add_distrib]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono k.le_succ)
      (fun _ _ _ => abs_nonneg _)) (single_le_sum (f := fun j => cost (π^[j] x))
      (fun _ _ => c _) (mem_range.mpr k.lt_succ_self))
  refine (sum_le_sum l).trans ?_
  rw [sum_comm]
  have g (j : ℕ) : ∑ x ∈ U, a (π^[j] x) ≤ ∑ x, a x := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => p _)) ?_
    exact le_of_eq (Equiv.sum_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp
      (i.iterate j))) a)
  refine (sum_le_sum fun j _ => g j).trans_eq ?_
  simp [a,sum_add_distrib,mul_add]

def toll (G : Ground X) (R : ℕ) (w : X → ℝ) (y : X) :=
  ∑ z, ind (G.dist z y ≤ R) * w z

include C in
omit [DecidableEq X] in
theorem toll_bound (R : ℕ) (w : X → ℝ) (p : ∀ x, 0 ≤ w x) :
    ∑ y, toll G R w y ≤ (((2*R+1:ℕ):ℝ)^3)*∑ z, w z := by
  unfold toll
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_mul,hits_sum]
  apply mul_le_mul_of_nonneg_right _ (p z)
  exact_mod_cast C.ball_card z R

theorem centered_bound {R : ℕ} (g : RangeOK B N J) (b : Ample B) (r : R ≤ N)
    (π : X → X) (i : Injective π) (U P O : Finset X) (f : X → ℝ)
    (z : ∀ x ∈ P, f x = 0) (a : ∀ x, ∃ n, f (π^[n] x) = 0)
    (d : ℕ) (t : ∀ x ∈ U, ∃ k ≤ d, π^[k] x ∈ P ∨
      ∃ y, ¬C.irregular B J R O y ∧ π^[k] x ∉ O ∧ G.dist y (π^[k] x) ≤ R) :
    ∑ x ∈ U, |f x - C.value B O f J 0| ≤ ((d:ℝ)+1) *
      ((1+(P.card:ℝ))*(∑ x, |f (π x) - f x|) +
       ((2*R+1:ℕ):ℝ)^3*(oscFactor B R * vol X / 16^J * Real.sqrt (G.energy O f))) := by
  let v := C.value B O f J 0
  let w := osc G B J R O f
  let cost := fun x => ind (x ∈ P) * |v| + toll G R w x
  have pn (x y) : 0 ≤ ind (G.dist y x ≤ R) * w y :=
    mul_nonneg (ind_mem _).1 (osc_nonneg ..)
  have q (x) : 0 ≤ ind (x ∈ P) * |v| := mul_nonneg (ind_mem _).1 (abs_nonneg _)
  have c (x) : 0 ≤ cost x := add_nonneg (q _) (sum_nonneg fun y _ => pn x y)
  refine le_trans (gate_sum π i U f cost v d c ?_) ?_
  · intro x hx
    obtain ⟨k,hk,h⟩ := t x hx
    refine ⟨k,hk,?_⟩
    unfold cost
    rcases h with h|⟨y,h,h',d'⟩
    · rw [z _ h,zero_sub,abs_neg,ind_true h,one_mul]
      exact le_add_of_nonneg_right (sum_nonneg fun y _ => pn _ y)
    refine le_add_of_nonneg_of_le (q _) ((C.terminal f g b le_rfl (by decide) r h _ h' d').trans ?_)
    exact le_trans (by rw [ind_true d',one_mul])
      (single_le_sum (f := fun y => ind (G.dist y (π^[k] x) ≤ R)*w y)
        (fun y _ => pn _ y) (mem_univ y))
  have u : |v| ≤ ∑ x, |f (π x) - f x| := value_bound C B J O f (fun x => first_zero π f x (a x)) _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold cost
  rw [sum_add_distrib,← sum_mul,hits_sum,filter_mem_eq_inter,univ_inter,
    ← add_assoc,add_mul,one_mul]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left u (by positivity)))
    ((toll_bound C R w (fun _ => osc_nonneg ..)).trans (mul_le_mul_of_nonneg_left
      (full_osc C O f g R) (by positivity)))

end Gap

end PD3
