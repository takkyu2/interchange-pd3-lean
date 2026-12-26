module

public import PD3.PortMeanStep

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

open Current
variable (D : Probe I X) {ψ : X → X} {Z : Finset X} {l m : List I}
  {h : I → Bool} {K q : ℝ} {u : I × X → ℝ} {z : I × X}

open Probe.Layout
variable {Y : Finset (I × X)} {f : I → ℝ} {η : X → ℕ}

theorem open_slit (v : Thin D h p) {w : I → Bool} (t : 0 < (joint D.p).mass w)
    (g : row D.bare (D.bias f) w z ≠ 0) : z ∈ D.slit h univ := by
  obtain ⟨i,x⟩ := z
  by_cases b : (i,x) ∈ D.unmarked
  · exact False.elim (g (by simp [row,Probe.bias,mask,b]))
  let y := blend D.locked D.w w
  change D.bias f (i,x) (D.C₀.perm y (i,x)) ≠ 0 at g
  have c : (D.C₀.edge i).Touch x := by
    by_contra m
    rw [D.C₀.fixed _ _ _ m] at g
    exact g (by simp [Probe.bias,mask,GateCharge.spatial,GateCharge.weight,GateCharge.signed])
  have a : y i = true := by
    by_contra m
    exact g (by simp [Probe.bias,mask,GateCharge.spatial,GateCharge.weight,GateCharge.signed,
      Circuit.action,Bool.eq_false_iff.mpr m])
  refine (D.in_slit ..).mpr ⟨mem_univ _,c,?_⟩
  unfold y blend at a
  split at a
  · exact v.enabled v.active a
  exact v.enabled t a

theorem fresh_step (v : Thin D h p) (a : ∀ i, |f i| ≤ 1) :
    freshEnergy D.bare D.p (D.bias f) ≤ sumW D.C h 2 := by
  have t := counted_slits D (h := h) (fun _ => 1) (fun _ => zero_le_one)
  simp only [sum_const,nsmul_eq_mul,mul_one] at t
  refine le_trans (b := ∑ z, ind (z ∈ D.slit h univ)) ?_ ?_
  · refine sum_le_sum fun z _ => ?_
    rw [← (joint D.p).const (ind (z ∈ D.slit h univ))]
    refine (joint D.p).mono_on fun w s => ?_
    by_cases c : row D.bare (D.bias f) w z = 0
    · rw [c,zero_pow (by decide : 2 ≠ 0)]
      exact (ind_mem _).1
    rw [ind_true (open_slit D v s c)]
    have q : |row D.bare (D.bias f) w z| ≤ 1 := by
      unfold row Probe.bias mask
      split
      · norm_num
      exact (D.spatial_bound f _ _).trans (a z.1)
    simpa using pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [hits_sum,filter_mem_eq_inter,univ_inter]
  refine t.trans (sum_le_sum fun x _ => ?_)
  have b := one_weight D.C h x
  exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)).trans (le_self_pow₀ b (by decide))

omit [DecidableEq X] in
theorem count_sum (S : Schedule I X) (h : I → Bool) :
    (candidates h:ℝ) ≤ sumW S h 2 := by
  have c : univ.filter (fun i => h i = true) ⊆
      univ.biUnion (fun x => (Flags.incident S x).filter fun i => h i = true) := by
    intro i hi
    exact mem_biUnion.mpr ⟨(S.edge i).x,mem_univ _,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩,(mem_filter.mp hi).2⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card c).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun x _ => ?_
  have b := one_weight S h x
  exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)).trans (le_self_pow₀ b (by decide))

theorem reference_cost (v : Thin D h p) (a : ∀ i, |f i| ≤ 1) :
    refEnergy D.C₀.wiring D.p D.P (GateCharge.spatial D.C₀ f) D.w ≤
      2*sumW D.C h 2 + 2*D.bareWork (D.compensator f) :=
  (square_correct D.bare D.p (D.compensator f) (D.bias f)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (fresh_step D v a) (by norm_num)) le_rfl)


def destination (f : I → ℝ) (u : I × X → ℝ) :=
  ∑ z, (joint D.p).E fun w => row D.bare (D.bias f) w z * u (D.bare.perm w z)

theorem expand (f : I → ℝ) (u : I × X → ℝ) :
    freshEnergy D.bare D.p (correct (D.bias f) u) =
      freshEnergy D.bare D.p (D.bias f) + D.bareWork u +
        2*destination D f u - 2*refreshed D f u := by
  unfold freshEnergy Probe.bareWork dissipation refreshed Current.drift destination
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [← Law.mul_const,← Law.const_mul,← Law.const_mul,← Law.add,← Law.add,← Law.sub]
  refine (joint D.p).congr fun w => ?_
  simp only [row,correct]
  ring

/-- The linear term in the stopped second moment uses the destination row. -/
theorem corrector_identity (a : D.Active) (f : I → ℝ) :
    refEnergy D.C₀.wiring D.p D.P (GateCharge.spatial D.C₀ f) D.w =
      freshEnergy D.bare D.p (D.bias f) + 2*destination D f (D.compensator f) := by
  change freshEnergy D.bare D.p (correct (D.bias f) (D.compensator f)) = _
  rw [expand,adjusted_work D a]
  ring


end Conduct
end Gap

end PD3
