module

public import PD3.ShellCost

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Moving

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j k r R : ℕ} (C : Chart 3 N G)


variable {ι : Type} {T : Finset ι} {y : ι → X} {A : ℕ}

variable {H d : ℕ} {W : Finset X} {z : X} {b : X → Prop}

include C in
omit [DecidableEq X] in
theorem thin_shell {p : ℕ → X}
    (a : ∀ i ∈ range d, G.dist z (p i) ≤ i+H ∧ i ≤ G.dist z (p i)+H) :
    Thin G (range d) p (2*H+7) := by
  intro x r h
  have g : ((range d).filter fun i => G.dist (p i) x ≤ 3*r) ⊆
      Icc (G.dist z x - (H+3*r)) (G.dist z x + (H+3*r)) := by
    intro i hi
    obtain ⟨u,m⟩ := mem_filter.mp hi
    obtain ⟨k,l⟩ := a i u
    have := C.triangle k m
    rw [C.symm] at m
    have := C.triangle (le_refl (G.dist z x)) m
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  refine (card_le_card g).trans ?_
  rw [Nat.card_Icc]
  have := Nat.le_mul_of_pos_right H h
  rw [add_mul,mul_assoc]
  omega

include C in
omit [DecidableEq X] in
theorem shells (e : Frequent G r H b) (s : Spans G d W) (q : r ≤ d) (a : z ∈ W) :
    ∃ p : ℕ → X, Thin G (range d) p (2*H+7) ∧
      ∀ i ∈ range d, p i ∈ W ∧ ¬b (p i) := by
  let _ : Nonempty X := ⟨z⟩
  have h : Spans G r W := fun x hx j hj => s x hx j (hj.trans q)
  have v (i : ℕ) (hi : i ∈ range d) :
      ∃ y ∈ W, ¬b y ∧ G.dist z y ≤ i+H ∧ i ≤ G.dist z y + H := by
    obtain ⟨x,hx,m⟩ := s _ a i (mem_range.mp hi).le
    obtain ⟨y,hy,l,t⟩ := e W h _ hx
    refine ⟨y,hy,t,C.triangle m.le l,m.ge.trans ?_⟩
    exact C.triangle (le_refl _) ((C.symm ..).trans_le l)
  choose! p hp f using v
  exact ⟨p,thin_shell C (z := z) fun i hi => (f i hi).2,fun i hi => ⟨hp i hi,(f i hi).1⟩⟩

include C in
omit [DecidableEq X] in
theorem thin_near {p : ι → X} (h : Thin G T y A) (l : ∀ i ∈ T, G.dist (y i) (p i) ≤ H) :
    Thin G T p (A*(H+1)) := by
  intro x r hr
  have m : (T.filter fun i => G.dist (p i) x ≤ 3*r) ⊆
      (T.filter fun i => G.dist (y i) x ≤ 3*(H+r)) := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨a,(C.triangle (l i a) b).trans (by omega)⟩
  refine ((card_le_card m).trans (h x _ (by omega))).trans ?_
  rw [mul_assoc,add_mul,one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hr) _)

theorem mult (h : Thin G T y A) (p : ι → X)
    (l : ∀ i ∈ T, G.dist (y i) (p i) ≤ H) (F : X → ℝ) (n : ∀ x, 0 ≤ F x) :
    ∑ i ∈ T, F (p i) ≤ (A:ℝ)*(H+1) * ∑ x, F x := by
  let g := fun x => T.filter fun i => p i = x
  have k (x) : (g x).card ≤ A*(H+1) := by
    refine le_trans (card_le_card ?_) (h x (H+1) (by omega))
    intro i hi
    obtain ⟨t,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨t,by rw [← e]; exact (l _ t).trans (by omega)⟩
  rw [← sum_fiberwise T p (fun i => F (p i)),mul_sum]
  apply sum_le_sum
  intro x _
  refine (sum_le_card_nsmul _ _ (F x) ?_).trans ?_
  · intro i hi
    rw [(mem_filter.mp hi).2]
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast k x) (n x)

end Moving
end Gap

end PD3
