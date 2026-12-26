module

public import PD3.Transfer

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route

section
variable {X : Type} [DecidableEq X]

/-- One of the next t full-period positions is a test point. -/
def soon (π : X → X) (T : Finset X) (t : ℕ) (x : X) : Prop :=
  ∃ k : ℕ, k < t ∧ π^[k+1] x ∈ T

def prefixSites (π : X → X) (t : ℕ) (U : Finset X) : Finset X :=
  U.biUnion fun x => (range t).image fun k => π^[k+1] x

theorem card_prefix (π : X → X) (t : ℕ) (U : Finset X) :
    (prefixSites π t U).card ≤ t*U.card := by
  rw [mul_comm]
  apply card_biUnion_le_card_mul
  intro i hi
  exact card_image_le.trans_eq (card_range _)

theorem prefix_mem {π : X → X} {t : ℕ} {U : Finset X} {x : X} (hx : x ∈ U)
    {k : ℕ} (hk : k < t) : π^[k+1] x ∈ prefixSites π t U :=
  mem_biUnion.mpr ⟨_,hx,mem_image.mpr ⟨k,mem_range.mpr hk,rfl⟩⟩

variable [Fintype X] [Nonempty X]

theorem prefix_price {N : ℝ} (hn : 0 ≤ N) (hv : N ≤ vol X)
    (π : X → X) (U : Finset X) (t : ℕ) (ht : (t:ℝ)*N ≤ vol X/2) :
    (1/2:ℝ)^U.card ≤ (chooseSet X (N / vol X)).prob (Disjoint (prefixSites π t U)) := by
  have p₀ := div_nonneg hn (vol_pos X).le
  have p₁ : N / vol X ≤ 1 := div_le_one_of_le₀ hv (vol_pos X).le
  have h : 1/2 ≤ (1 - N/vol X)^t := by
    have j := one_add_mul_le_pow (show (-2:ℝ) ≤ -(N / vol X) by linarith) t
    have l : (t:ℝ)*(N / vol X) ≤ 1/2 := by
      rw [←mul_div_assoc,div_le_iff₀ (vol_pos X)]
      linarith
    rw [sub_eq_add_neg]
    linarith
  refine (pow_le_pow_left₀ (by norm_num) h _).trans ?_
  rw [← pow_mul,choose_void p₀ p₁]
  exact pow_le_pow_of_le_one (sub_nonneg.mpr p₁) (sub_le_self _ p₀) (card_prefix ..)
end

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  (C : Schedule I X)

theorem lag_spatial (w : I → Bool) (T A : Finset X) {x : X} {t : ℕ}
    (h : soon (C.spatial w) T t x) (ha : ∀ k < t, (C.spatial w)^[k+1] x ∉ A) :
    C.circuit.wiring.hits (face C.circuit.first T ∪ face C.circuit.first A)
      (face C.circuit.first T \ face C.circuit.first A) w (C.circuit.first,x) := by
  let i := C.circuit.first
  let z := (i,x)
  let P := face i T ∪ face i A
  let π := C.circuit.perm w
  let m := Fintype.card I
  have mp : 0 < m := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨k,hk,h⟩ := h
  have b : π^[m*(k+1)-1] (π z) ∈ P := by
    have e : 0 < m*(k+1) := by positivity
    rw [← iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel e,C.repeat_period]
    exact mem_union_left _ ((in_face ..).mpr ⟨rfl,h⟩)
  have a : Live π P z := ⟨_,b⟩
  let r := lag π P z
  have rle : r ≤ m*(k+1)-1 := lag_le b
  have y : π^[r+1] z ∈ P := a.mem
  have g : (π^[r+1] z).1 = i := by
    rcases mem_union.mp y with d|d <;> exact (in_face _ _ _ _ |>.mp d).1
  rw [C.follow] at g
  obtain ⟨j,e⟩ := C.divides (r+1) g
  change r+1 = m * j at e
  have a1 : j ≠ 0 := by intro hj; simp [hj] at e
  have ep : 0 < m*(k+1) := by positivity
  have a2 : j ≤ k+1 := le_of_mul_le_mul_left (by rw [← e]; omega) mp
  change Route.exit π P z ∈ (face i T \ face i A).image some
  rw [Route.exit,ite_eq_left a]
  change some (π^[r+1] z) ∈ _
  apply mem_image_of_mem
  have out : π^[r+1] z ∉ face i A := by
    rw [e,C.repeat_period,in_face]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a1
    exact fun d => ha l (by omega) d.2
  exact mem_sdiff.mpr ⟨(mem_union.mp y).resolve_right out,out⟩

end PD3
