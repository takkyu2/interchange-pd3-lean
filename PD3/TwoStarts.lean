module

public import Toth34.Mass
public import Toth34.Cycles
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers
namespace Two

variable {X Y : Type} {π : X → X} {m : ℕ} {x y : X}
def Near (π : X → X) (m : ℕ) (x y : X) := ∃ k ≤ m, π^[k] x = y
def Same (π : X → X) (x y : X) := ∃ k : ℕ, π^[k] x = y
def Ready (π : X → X) (m : ℕ) (x y : X) :=
  Long π x m ∧ Long π y m ∧ ¬ Near π m x y ∧ ¬ Near π m y x
def charge (π : X → X) (m : ℕ) (x y : X) : ℝ :=
  ind (Ready π m x y) * (2 * ind (Same π x y) - 1)

theorem apart (h : Ready π m x y) : x ≠ y :=
  fun e => h.2.2.1 ⟨0,Nat.zero_le _,e⟩

theorem separate (h : Ready π m x y) (u : Injective π)
    {k l : ℕ} (a : k ≤ m) (b : l ≤ m) : π^[k] x ≠ π^[l] y := by
  intro e
  rcases le_total k l with g|g
  · apply h.2.2.2
    refine ⟨l-k,by omega,u.iterate k ?_⟩
    rw [← iterate_add_apply,Nat.add_sub_of_le g,e]
  apply h.2.2.1
  refine ⟨k-l,by omega,u.iterate l ?_⟩
  rw [← iterate_add_apply,Nat.add_sub_of_le g,e]

theorem far_long (h : Same π x y) (f : ¬Near π m x y) (u : Injective π) :
    Long π x m ∧ Long π y m := by
  obtain ⟨n,rfl⟩ := h
  have a : Long π x m := by
    intro i hi e
    have d : IsPeriodicPt π (i+1) x := e
    exact f ⟨n%(i+1),le_trans (Nat.mod_lt n (Nat.succ_pos i)).le hi,
      d.iterate_mod_apply n⟩
  refine ⟨a,fun i hi e => a i hi (u.iterate n ?_)⟩
  rwa [← iterate_add_apply,add_comm,iterate_add_apply]

theorem charge_bound (π : X → X) (m : ℕ) (x y : X) :
    |charge π m x y| ≤ 1 := by
  unfold charge ind
  split <;> split <;> norm_num

theorem price (u : Injective π) (m : ℕ) (x y : X) :
    |2*ind (Same π x y) - ind (Long π x m ∧ Long π y m) - charge π m x y| ≤
      2*(ind (Near π m x y)+ind (Near π m y x)) := by
  by_cases f : Near π m x y ∨ Near π m y x
  · have e : ¬Ready π m x y := fun h => (not_or.mpr h.2.2) f
    rw [charge,ind_false e,zero_mul,sub_zero]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ind_or ..) (by norm_num : (0:ℝ) ≤ 2))
    rw [ind_true f,abs_le]
    constructor <;> linarith [ind_mem (Same π x y),ind_mem (Long π x m ∧ Long π y m)]
  have e : Ready π m x y ↔ Long π x m ∧ Long π y m :=
    ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,not_or.mp f⟩⟩
  rw [ind_false (not_or.mp f).1,ind_false (not_or.mp f).2,charge,e]
  by_cases h : Same π x y
  · rw [ind_true h,ind_true (far_long h (not_or.mp f).1 u)]
    norm_num
  rw [ind_false h]
  simp

variable [Fintype Y] [Nonempty Y]

def avg (f : Y → Y → ℝ) := (uniform Y).E fun x => (uniform Y).E (f x)

theorem avg_flip (f : Y → Y → ℝ) : avg (fun x y => f y x) = avg f := by
  simp only [avg,uniform_E,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem avg_sub (f g : Y → Y → ℝ) :
    avg (fun x y => f x y - g x y) = avg f - avg g := by simp [avg]

theorem avg_add (f g : Y → Y → ℝ) :
    avg (fun x y => f x y + g x y) = avg f + avg g := by simp [avg]

theorem avg_mul (a : ℝ) (f : Y → Y → ℝ) :
    avg (fun x y => a*f x y) = a * avg f := by simp [avg,Law.const_mul]

theorem avg_le (f g : Y → Y → ℝ) (h : ∀ x y, f x y ≤ g x y) : avg f ≤ avg g :=
  (uniform Y).mono fun x => (uniform Y).mono (h x)

theorem abs_le_avg {f g : Y → Y → ℝ} (h : ∀ x y, |f x y| ≤ g x y) :
    |avg f| ≤ avg g := by
  rw [abs_le]
  have e : -avg g = avg (fun x y => -g x y) := by simp [avg]
  exact ⟨e.le.trans (avg_le _ _ fun x y => (abs_le.mp (h x y)).1),
    avg_le _ _ fun x y => (abs_le.mp (h x y)).2⟩


theorem avg_abs (f : Y → Y → ℝ) {a : ℝ} (h : ∀ x y, |f x y| ≤ a) :
    |avg f| ≤ a := by
  refine (abs_le_avg (g := fun _ _ => a) h).trans_eq ?_
  simp [avg]

theorem rare (π : X → X) (u : Y → X) (hu : Injective u) (m : ℕ) :
    avg (fun x y => ind (Near π m (u x) (u y))) ≤ (m+1:ℝ)/vol Y := by
  unfold avg
  refine ((uniform Y).mono (g := fun _ => ((m:ℝ)+1)/vol Y) ?_).trans_eq (Law.const ..)
  intro x
  let A := univ.filter (fun y => Near π m (u x) (u y))
  have h : A.image u ⊆ (range (m+1)).image (fun i => π^[i] (u x)) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨k,hk,e⟩ := (mem_filter.mp hy).2
    exact mem_image.mpr ⟨k,mem_range.mpr (by omega),e⟩
  have a : A.card ≤ m+1 := by
    rw [← card_image_of_injective A hu]
    exact (card_le_card h).trans (card_image_le.trans_eq (card_range _))
  rw [uniform_E]
  have c := sum_ind A
  simp only [A,mem_filter,mem_univ,true_and] at c
  rw [c]
  exact div_le_div_of_nonneg_right (by exact_mod_cast a) (vol_pos Y).le


theorem compare (u : Y → X) (hu : Injective u) (hi : Injective π) (m : ℕ) :
    |2*avg (fun x y => ind (Same π (u x) (u y))) -
      ((uniform Y).E fun x => ind (Long π (u x) m))^2 -
      avg (fun x y => charge π m (u x) (u y))| ≤
      4*((m:ℝ)+1)/vol Y := by
  have e := abs_le_avg fun x y => price hi m (u x) (u y)
  rw [avg_sub,avg_sub,avg_mul,avg_mul,avg_add,
    avg_flip (fun x y => ind (Near π m (u x) (u y)))] at e
  have f : avg (fun x y => ind (Long π (u x) m ∧ Long π (u y) m)) =
      ((uniform Y).E fun x => ind (Long π (u x) m))^2 := by
    simp only [avg,ind_and,Law.const_mul,Law.mul_const,pow_two]
  rw [f] at e
  refine e.trans ?_
  rw [mul_div_assoc]
  linarith only [rare π u hu m]

end Two

end PD3
