module

public import PD3.Elapsed

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks Marks Gap Gap.Wind VectorOrder
variable {s η K : ℝ} {n r k m j : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {ρ σ : Equiv.Perm I} {S : Finset I}
  {a : Fin k → I} {y : I → Point 3 n}

open Toth34.Route Current Splice
variable {X : Type} [Fintype X] [DecidableEq X] {π : Equiv.Perm X} {x : I → X}
  {i : I} {t u : ℕ}

def strip (π : Equiv.Perm X) (z : X) (t : ℕ) :=
  (range t).image (fun j => π^[j] z)

theorem strip_inj {z : X} (a : t ≤ (orbitIn univ π z).card) :
    Set.InjOn (fun j => π^[j] z) ↑(range t) := by
  have b : 0 < (orbitIn univ π z).card := card_pos.mpr ⟨_,self_mem π (mem_univ _)⟩
  have g := (long_iff π.injective (fun y _ => mem_univ (π y)) (mem_univ z) (t-1)).mpr (by omega)
  exact (initial_inj π.injective g).mono (Finset.coe_subset.mpr (range_mono (by omega)))

theorem strip_card {z : X} (a : t ≤ (orbitIn univ π z).card) : (strip π z t).card = t := by
  rw [strip,card_image_of_injOn (strip_inj a),card_range]

theorem strip_lap (π : Equiv.Perm X) (z : X) :
    strip π z (orbitIn univ π z).card = orbitIn univ π z := by
  refine eq_of_subset_of_card_le ?_ (strip_card le_rfl).ge
  intro u e
  obtain ⟨k,_,rfl⟩ := mem_image.mp e
  exact mem_filter.mpr ⟨mem_univ _,k,rfl⟩

def density (x : I → X) (z : X) := (∑ i, ind (x i = z)) / vol I

def clockErr (x : I → X) (z : X) := density x z - 1 / vol X

omit [DecidableEq I] [DecidableEq X] [Fintype X] in
theorem density_nn (x : I → X) (z : X) : 0 ≤ density x z :=
  div_nonneg (sum_nonneg fun _ _ => (ind_mem _).1) (Nat.cast_nonneg _)

omit [DecidableEq I] [Fintype X] in
theorem density_inj (h : Injective x) (z : X) : density x z = ind (z ∈ pins x) / vol I := by
  unfold density
  congr 1
  rw [← sum_image h.injOn (f := fun v => ind (v = z))]
  change ∑ v ∈ pins x, ind (v = z) = _
  by_cases b : z ∈ pins x
  · rw [sum_eq_single_of_mem z b (fun _ _ u => ind_false u),ind_true b,ind_true rfl]
  rw [ind_false b]
  exact sum_eq_zero fun _ h => ind_false (fun e => b (e ▸ h))

omit [DecidableEq I] [Fintype X] in
theorem density_sum (x : I → X) (U : Finset X) :
    ∑ z ∈ U, density x z = frac (fun z => z ∈ U) x := by
  unfold density frac
  rw [← sum_div,sum_comm]
  rw [← sum_ind (hits (fun z => z ∈ U) x)]
  refine congrArg (· / vol I) (sum_congr rfl fun i _ => ?_)
  simp only [hits,mem_filter,mem_univ,true_and]
  by_cases b : x i ∈ U
  · rw [sum_eq_single_of_mem _ b (fun _ _ e => ind_false (Ne.symm e)),ind_true b,ind_true rfl]
  rw [ind_false b]
  exact sum_eq_zero fun z hz => ind_false (fun e => b (e.symm ▸ hz))

omit [DecidableEq I] in
theorem clock_strip {z : X} (a : t ≤ (orbitIn univ π z).card) (x : I → X) :
    paid π (clockErr x) z t = frac (fun v => v ∈ strip π z t) x - t / vol X := by
  rw [paid,← sum_image (strip_inj a)]
  change ∑ v ∈ strip π z t, (density x v - 1/vol X) = _
  rw [sum_sub_distrib,density_sum,sum_const,strip_card a,nsmul_eq_mul,mul_one_div]

theorem clock_average [Nonempty I] [Nonempty X] {z : X}
    (a : t ≤ (orbitIn univ π z).card) :
    (batch I X).E (fun x => |paid π (clockErr x) z t|) ≤ noise (Fintype.card I) := by
  have h : (uniform X).prob (fun v => v ∈ strip π z t) = t / vol X := by
    rw [Law.prob,uniform_E]
    rw [sum_ind,strip_card a]
  simp only [clock_strip a,← h]
  exact batch_noise _

omit [DecidableEq I] in
theorem elapsed_error (π : Equiv.Perm X) (h : Injective x) (i : I) (t : ℕ) :
    paid π (clockErr x) (x i) (elapsed π x i t) =
      (t:ℝ)/vol I - elapsed π x i t / vol X := by
  simp only [paid,clockErr,density_inj h,sum_sub_distrib,← sum_div,sum_const,
    card_range,nsmul_eq_mul,mul_one]
  exact congrArg (fun z => z / vol I - (elapsed π x i t:ℝ) / vol X) (elapsed_hits π h i t)
end ArcRoot

end PD3
