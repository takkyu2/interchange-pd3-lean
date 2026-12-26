module

public import PD3.Parts

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Current Parts
namespace Contact

variable {X : Type} [DecidableEq X] [Fintype X] {π τ : Equiv.Perm X}
  {P U V : Finset X} {x y a b : X} {W : X → X → ℝ}

/-- Geometry of a possible switch. No stochastic independence in W. -/
def Network (W : X → X → ℝ) := (∀ x y, 0 ≤ W x y) ∧
  (∀ x y, W x y = W y x) ∧ ∀ x, ∑ y, W x y ≤ 8

def across (W : X → X → ℝ) (U V : Finset X) := ∑ x ∈ U, ∑ y ∈ V, W x y

omit [DecidableEq X] in
theorem Network.symm (h : Network W) (U V : Finset X) :
    across W U V = across W V U := by
  unfold across
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => h.2.1 ..

omit [DecidableEq X] in
theorem Network.paid (h : Network W) (U : Finset X) (x : X) :
    0 ≤ ∑ y ∈ U, W x y ∧ ∑ y ∈ U, W x y ≤ 8 :=
  ⟨sum_nonneg fun _ _ => h.1 ..,(sum_le_sum_of_subset_of_nonneg (subset_univ U)
    (fun _ _ _ => h.1 ..)).trans (h.2.2 x)⟩

omit [DecidableEq X] in
theorem Network.bounds (h : Network W) (U V : Finset X) :
    0 ≤ across W U V ∧ across W U V ≤ 8*U.card := by
  refine ⟨sum_nonneg fun _ _ => (h.paid ..).1,?_⟩
  unfold across
  simpa only [nsmul_eq_mul,mul_comm (U.card:ℝ)] using
    sum_le_card_nsmul U (fun x => ∑ y ∈ V, W x y) 8 (fun x _ => (h.paid V x).2)

def outside (π : Equiv.Perm X) (P : Finset X) (a : X) := space π P \ inputs π P a

def out (W : X → X → ℝ) (π : Equiv.Perm X) (P : Finset X) (a : X) :=
  across W (inputs π P a) (outside π P a)

def avgRow (W : X → X → ℝ) (π : Equiv.Perm X) (P : Finset X) (a : X) :=
  out W π P a / (outside π P a).card

def netRow (W : X → X → ℝ) (π : Equiv.Perm X) (P : Finset X) (a z : X) :=
  if z ∈ outside π P a then (∑ y ∈ inputs π P a, W z y) - avgRow W π P a else 0

def err (W : X → X → ℝ) (π : Equiv.Perm X) (P : Finset X) (a b : X) :=
  ∑ z ∈ inputs π P b, netRow W π P a z

def sqRow (W : X → X → ℝ) (π : Equiv.Perm X) (P : Finset X) (a : X) :=
  ∑ b ∈ P, err W π P a b ^ 2

def loss (W : X → X → ℝ) (π : Equiv.Perm X) (P : Finset X) :=
  ∑ a ∈ P, ∑ b ∈ P, |err W π P a b|

def block (W : X → X → ℝ) (π : Equiv.Perm X) (P : Finset X) (a b : X) :=
  if a = b then 0 else across W (inputs π P a) (inputs π P b)

def volume (π : Equiv.Perm X) (P : Finset X) := ((space π P).card:ℝ)

def total (W : X → X → ℝ) (π : Equiv.Perm X) (P : Finset X) := ∑ a ∈ P, out W π P a

def rate (W : X → X → ℝ) (π : Equiv.Perm X) (P : Finset X) :=
  total W π P / volume π P

theorem Network.outer (h : Network W) (π : Equiv.Perm X) (P : Finset X) (a : X) :
    0 ≤ out W π P a ∧ out W π P a ≤ 8*(outside π P a).card := by
  rw [out,h.symm]
  exact h.bounds ..

theorem Network.norm (h : Network W) (π : Equiv.Perm X) (P : Finset X) (a : X) :
    avgRow W π P a * (outside π P a).card = out W π P a ∧
      0 ≤ avgRow W π P a ∧ avgRow W π P a ≤ 8 := by
  obtain ⟨k,g⟩ := h.outer π P a
  unfold avgRow
  rcases (Nat.cast_nonneg (α := ℝ) (outside π P a).card).eq_or_lt with l|l
  · rw [← l] at g ⊢
    simp [show out W π P a = 0 by linarith]
  exact ⟨div_mul_cancel₀ _ l.ne',div_nonneg k l.le,(div_le_iff₀ l).mpr g⟩

theorem Network.zero (h : Network W) (π : Equiv.Perm X) (P : Finset X) (a : X) :
    ∑ z, netRow W π P a z = 0 := by
  unfold netRow
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,sum_const,nsmul_eq_mul,
    mul_comm _ (avgRow ..),(h.norm ..).1]
  exact sub_eq_zero.mpr (h.symm _ _)

theorem Network.bound (h : Network W) (π : Equiv.Perm X) (P : Finset X) (a z : X) :
    |netRow W π P a z| ≤ 8 := by
  unfold netRow
  split
  · have t := (h.norm π P a).2
    have u := h.paid (inputs π P a) z
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  norm_num

theorem unchanged {Y : X → X → ℝ}
    (f : W = Y) (d : dead π P = dead τ P) (t : inputs π P a = inputs τ P a) :
    netRow W π P a = netRow Y τ P a := by
  funext z
  simp [netRow,avgRow,out,outside,space,d,t,f]

theorem Network.deviation (h : Network W) (ha : a ∈ P) (hb : b ∈ P) (e : a ≠ b)
    (π : Equiv.Perm X) :
    err W π P a b = block W π P a b - avgRow W π P a * (inputs π P b).card := by
  have v (z) (hz : z ∈ inputs π P b) : z ∈ outside π P a :=
    mem_sdiff.mpr ⟨sub_space hb hz,fun t => e (input_unique ha hb t hz)⟩
  unfold err netRow block
  rw [ite_eq_right e,h.symm,sum_congr rfl (fun z hz =>
    ite_eq_left (v z hz)),sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm _ (avgRow ..)]
  rfl

theorem self_zero (W : X → X → ℝ) (π : Equiv.Perm X) (P : Finset X) (a : X) :
    err W π P a a = 0 := by
  apply sum_eq_zero
  intro z h
  exact ite_eq_right (fun k : z ∈ outside π P a => (Finset.mem_sdiff.mp k).2 h)


end Contact

end PD3
