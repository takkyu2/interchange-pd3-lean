module

public import PD3.Inner

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Current Parts
namespace Contact

variable {X : Type} [DecidableEq X] [Fintype X] {π τ : Equiv.Perm X}
  {P U V : Finset X} {x y a b : X} {W : X → X → ℝ}

variable {g r : ℕ}

def segment (W : X → X → ℝ) (π : Equiv.Perm X) (P : Finset X) (x y : X) (r : ℕ) :=
  across (cross W π P) (path π x r \ P) (path π y r \ P)

theorem path_live (w : x ∈ space π P) (r : ℕ) : path π x r ⊆ space π P := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact travel w _

theorem fits (w : x ∈ space π P) (l : Long π x r) : (r:ℝ) ≤ volume π P := by
  exact Nat.cast_le.mpr ((path_card l).ge.trans (card_le_card (path_live w r)))

theorem Network.rate_bound (h : Network W) (p : 0 < volume π P) :
    0 ≤ rate W π P ∧ rate W π P ≤ 8 :=
  ⟨div_nonneg (h.total_bound ..).1 p.le,(div_le_iff₀ p).mpr (h.total_bound ..).2⟩

theorem inner_size (s : small π P g) (w : x ∈ space π P) (l : Long π x r) :
    0 ≤ size π P (interior π P x r) ∧ size π P (interior π P x r) ≤ r ∧
    (r:ℝ) ≤ size π P (interior π P x r) + 2*g := by
  unfold size
  exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr ((card_le_card (inner_path ..)).trans_eq (path_card l)),
    by exact_mod_cast inner_card s w l⟩

theorem product_price {a b k m d t : ℝ} (p : 0 < m) (r : t ≤ m) (d₀ : 0 ≤ d)
    (h : 0 ≤ k ∧ k ≤ 8)
    (u : 0 ≤ a ∧ a ≤ t ∧ t ≤ a+2*d) (v : 0 ≤ b ∧ b ≤ t ∧ t ≤ b+2*d) :
    k*a*b/m ≤ k*t*t/m ∧ k*t*t/m ≤ k*a*b/m + 32*d := by
  have z := u.1.trans u.2.1
  constructor
  · exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left u.2.1 h.1)
      v.2.1 v.1 (mul_nonneg h.1 z)) p.le
  rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ p]
  have f : t*t - a*b ≤ 4*d*m := by
    nlinarith only [mul_le_mul_of_nonneg_right u.2.2 z,mul_le_mul_of_nonneg_left v.2.2 u.1,
      mul_le_mul_of_nonneg_left r d₀,mul_le_mul_of_nonneg_left (u.2.1.trans r) d₀]
  nlinarith only [mul_le_mul_of_nonneg_left f h.1,
    mul_le_mul_of_nonneg_right h.2 (mul_nonneg d₀ p.le)]

theorem Network.segment_bound (h : Network W) (s : small π P g)
    (v : 2*(g:ℝ) ≤ volume π P) (p : 0 < volume π P)
    (a : x ∈ space π P) (b : y ∈ space π P) (l : Long π x r) (k : Long π y r) :
    |segment W π P x y r - rate W π P * r * r / volume π P| ≤
      4*loss W π P + 96*g + 16*P.card := by
  have i := inner_size s a l
  have j := inner_size s b k
  have q := product_price p (fits a l) (Nat.cast_nonneg _) (h.rate_bound p) i j
  have z := h.rectangle s v p (inner_sub π P x r) (inner_sub π P y r)
  rw [abs_le] at z ⊢
  have u := (h.cuts π P).more (inner_path π P x r) (inner_path π P y r)
  have d := (h.cuts π P).mono (inner_path π P x r) (inner_path π P y r)
  rw [path_card l,path_card k] at u
  have e := (h.cuts π P).skip (path π x r) (path π y r) P
  have w := (h.cuts π P).mono (sdiff_subset : path π x r \ P ⊆ path π x r)
    (sdiff_subset : path π y r \ P ⊆ path π y r)
  unfold size rect segment at *
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) P.card]

def gate (W : X → X → ℝ) (π : Equiv.Perm X) (P : Finset X) (x y : X) :=
  if x ∉ P ∧ y ∉ P ∧ different π P x y then W x y else 0

omit [Fintype X] in
theorem segment_sum (W : X → X → ℝ) (P : Finset X) (l : Long π x r) (k : Long π y r) :
    segment W π P x y r = ∑ i ∈ range r, ∑ j ∈ range r,
      gate W π P (π^[i+1] x) (π^[j+1] y) := by
  have a (s : Finset X) : s \ P = s.filter (fun x => x ∉ P) := by ext; simp
  unfold segment across
  rw [a,a,sum_filter,path,sum_image (forward_inj l)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter,path,sum_image (forward_inj k)]
  by_cases h : π^[i+1] x ∈ P
  · simp only [gate,h,not_true_eq_false,false_and,ite_false,sum_const_zero]
  rw [ite_eq_left h]
  apply sum_congr rfl
  intro j _
  by_cases d : π^[j+1] y ∈ P
  · simp only [gate,d,not_true_eq_false,false_and,and_false,ite_false]
  by_cases m : different π P (π^[i+1] x) (π^[j+1] y) <;> simp only [cross,gate,h,d,m,ind,not_false_eq_true,true_and,ite_true,ite_false,one_mul,zero_mul]

end Contact

end PD3
