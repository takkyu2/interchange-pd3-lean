module

public import PD3.FlagWindow
public import PD3.StaticBound

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) (A : Finset I) (u : I × X → ℝ)
  {G : Ground X} {low K : ℝ} {h : I → Bool} {l : List I}

abbrev truePerm := D.C₀.perm D.w

def reset := Current.freeze D.C₀.wiring (D.bits ∪ A) D.w

def potentialAt (x : X) := u (D.i₀,x)

def stepDiff (z : I × X) := u (D.truePerm z) - u z

def unitEnergy (z : I × X) :=
  (joint D.p).E fun w => (u ((D.reset A).perm w z) - u z)^2

def work := Current.dissipation (D.reset A) D.p u

def stable := ∀ z : I × X, z.1 ≠ D.i₀ → u z = Current.transition (D.reset A) D.p u z

def flux (x : X) := ∑ i, |D.stepDiff u (i,x)|

def spend (x : X) := ∑ i, D.unitEnergy A u (i,x)

theorem unit_nonnegative (z) : 0 ≤ D.unitEnergy A u z :=
  (joint D.p).nonneg_E fun _ => sq_nonneg _

theorem spend_nonnegative (x) : 0 ≤ D.spend A u x :=
  sum_nonneg fun _ _ => D.unit_nonnegative A u _

theorem spend_sum : ∑ x, D.spend A u x = D.work A u := by
  unfold work Current.dissipation spend
  rw [sum_comm,Fintype.sum_prod_type]
  rfl

theorem work_nonnegative : 0 ≤ D.work A u := by
  rw [← D.spend_sum]; exact sum_nonneg fun _ _ => D.spend_nonnegative A u _

theorem energy_at (i : I) (x : X) (v : I → Bool) :
    (D.p i).mass (v i) * (u ((D.reset A).perm v (i,x)) - u (i,x))^2 ≤
      D.unitEnergy A u (i,x) := by
  let f := fun b : Bool => (u ((D.reset A).perm (fun _ => b) (i,x))-u (i,x))^2
  have e (w : I → Bool) : (u ((D.reset A).perm w (i,x))-u (i,x))^2 = f (w i) := by
    have y : (D.reset A).perm w (i,x) = (D.reset A).perm (fun _ => w i) (i,x) := by
      change D.C₀.perm (blend (D.bits ∪ A) D.w w) (i,x) =
        D.C₀.perm (blend (D.bits ∪ A) D.w (fun _ => w i)) (i,x)
      simp [Circuit.action,blend]
    rw [y]
  rw [unitEnergy,e]
  simp_rw [e]
  rw [joint_eval D.p i f]
  exact single_le_sum (f := fun b => (D.p i).mass b*f b)
    (fun b _ => mul_nonneg ((D.p i).nonneg _) (sq_nonneg _)) (mem_univ _)

theorem actual_price (z : I × X) (b : low ≤ (D.p z.1).mass (D.w z.1)) :
    low * (D.stepDiff u z)^2 ≤ D.unitEnergy A u z := by
  obtain ⟨i,x⟩ := z
  have e := D.energy_at A u i x D.w
  have d : (D.reset A).perm D.w = D.truePerm :=
    congrArg D.C₀.perm (Current.blend_refl _ _)
  rw [d] at e
  exact (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans e

theorem unflagged (k : D.stable A u) (e : D.p = Flags.rates low h)
    (a : D.Active) (i : I) (x : X) (b : i ≠ D.i₀)
    (d : ¬((D.C.edge i).Touch x ∧ h i = true)) : D.stepDiff u (i,x) = 0 := by
  have t (v : I → Bool) (p : 0 < (joint D.p).mass v) :
      (D.reset A).perm v (i,x) = D.truePerm (i,x) := by
    change D.C₀.perm (blend (D.bits ∪ A) D.w v) (i,x) = D.C₀.perm D.w (i,x)
    by_cases z : (D.C.edge i).Touch x
    · have j : h i ≠ true := fun r => d ⟨z,r⟩
      have l : v i ≠ true := fun r => j (Flags.status (p := low) (by rwa [← e] : 0 <
        (joint (Flags.rates low h)).mass v) r)
      have m : D.w i ≠ true := fun r => j (Flags.status (p := low) (by rw [← e]; exact a : 0 <
        (joint (Flags.rates low h)).mass D.w) r)
      simp [Circuit.action,blend,Bool.eq_false_iff.mpr l,Bool.eq_false_iff.mpr m]
    rw [D.C₀.fixed _ _ _ z,D.C₀.fixed _ _ _ z]
  apply sub_eq_zero.mpr
  exact ((k _ b).trans (((joint D.p).congr_on fun v p => congrArg u (t v p)).trans
    (Law.const ..))).symm


theorem flux_sq (a : D.Active) (e : D.p = Flags.rates low h)
    (z : 0 < low) (b : low ≤ 1/2) (c : Flags.Complete D.C G l K h) (k : D.stable A u)
    (x : X) :
    D.flux u x ^ 2 ≤ ((1+K)/low) * D.spend A u x := by
  let T := (Flags.incident D.C x).filter (fun i => h i = true)
  let U := insert D.i₀ T
  have t : (U.card:ℝ) ≤ 1+K := by
    have g : (U.card:ℝ) ≤ T.card+1 := by exact_mod_cast card_insert_le D.i₀ T
    have p : (T.card:ℝ) ≤ K := c.2 x
    linarith
  have m : D.flux u x = ∑ i ∈ U, |D.stepDiff u (i,x)| := by
    apply (sum_subset (subset_univ U) ?_).symm
    intro i _ hi
    have d : i ≠ D.i₀ := fun r => hi (mem_insert.mpr (.inl r))
    have f : ¬((D.C.edge i).Touch x ∧ h i = true) := fun r =>
      hi (mem_insert.mpr (.inr (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,r.1⟩,r.2⟩)))
    rw [D.unflagged A u k e a i x d f,abs_zero]
  rw [m]
  have g := weighted_cauchy U (fun _ => 1/low) (fun i => D.unitEnergy A u (i,x))
    (fun i => |D.stepDiff u (i,x)|) (fun _ => by positivity)
    (fun i => D.unit_nonnegative A u (i,x)) (by
      intro i _
      rw [sq_abs,one_div,inv_mul_eq_div]
      apply (le_div_iff₀' z).mpr
      apply D.actual_price A u
      rw [e]
      exact Flags.actual z b (by rw [← e]; exact a) i)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at g
  exact g.trans (mul_le_mul (div_le_div_of_nonneg_right t z.le)
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => D.unit_nonnegative A u _))
    (sum_nonneg fun _ _ => D.unit_nonnegative A u _)
    (div_nonneg ((Nat.cast_nonneg _).trans t) z.le))

theorem total_flux (a : D.Active) (e : D.p = Flags.rates low h)
    (z : 0 < low) (b : low ≤ 1/2) (c : Flags.Complete D.C G l K h) (k : D.stable A u)
    (r : 0 ≤ K) :
    (∑ x, D.flux u x)^2 ≤ vol X * ((1+K)/low) * D.work A u := by
  have d := weighted_cauchy univ (fun _ => (1+K)/low) (D.spend A u) (D.flux u)
    (fun _ => by positivity) (D.spend_nonnegative A u) (fun x _ => D.flux_sq A u a e z b c k x)
  rw [sum_const,nsmul_eq_mul,card_univ,D.spend_sum] at d
  exact d

end Probe
end Gap

end PD3
