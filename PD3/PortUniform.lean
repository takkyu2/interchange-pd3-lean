module

public import PD3.PortStudy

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

open Wind CurrentBand Slots MeshLift
set_option synthInstance.maxSize 512
variable {n m h : ℕ} {s q t ρ M : ℝ}

open Current
variable {d : Fin 3} {o : draw n s m} {l l' : List (Indices 3 n s m)}

theorem poisson_upper (hs : 0 < s) (hp : 0 < p) (u : p ≤ 1)
    {ρ D : ℝ} {slope : ℝ}
    (e : ∀ᶠ m in atTop,
      (lot n s ρ p m).E (referenceMean (table n s m) (direction 0) p) ≤
      V n * D + 32 * (lot n s ρ p m).E (netSquare 0) * slope + 1)
    (y : |slope| * (netMean s ρ n 0 / V n) ≤ 3) :
    Pin.mean s ρ n 0 ≤ |D| + 97 := by
  have b : Pin.mean s ρ n 0 * V n ≤ V n * D + 32 * netMean s ρ n 0 * slope + 1 := by
    refine le_of_tendsto_of_tendsto (study_limit hs ρ n) ((tendsto_const_nhds.add
      (((net_convergence hs hp u n ρ 0).const_mul 32).mul_const slope)).add_const 1) ?_
    filter_upwards [e,(limit_size s).eventually (ge_mem_nhds hp)] with m v h
    obtain ⟨m₀,m₁,_⟩ := mesh_bounds (tor n) hs m (le_trans h u)
    exact (study_bounds hs m₀.le hp (m₁.trans h) u n ρ).1.trans v
  have a : 0 ≤ netMean s ρ n 0 := by
    exact Law.nonneg_E _ fun _ => integral_nonneg fun _ => sq_nonneg _
  have z : 1 ≤ V n := by
    rw [vol_cube]
    exact one_le_pow₀ (by linarith [sideR_ge n])
  rw [← mul_div_assoc,div_le_iff₀ (V_pos n)] at y
  apply le_of_mul_le_mul_right _ (V_pos n)
  linarith only [b,y,z,mul_le_mul_of_nonneg_left (le_abs_self D) (V_pos n).le,
    mul_le_mul_of_nonneg_right (le_abs_self slope) a]

theorem uniform_mean :
    ∀ᶠ s : ℝ in atTop, ∃ (q : ℕ) (A : ℝ), 0 < A ∧
      ∀ e : ℕ, 0 < e → ∀ᶠ n in atTop, ∀ ρ ∈ Set.Ioc (0:ℝ) 1,
        logSide n^q ≤ ρ*V n → ρ^e*sideR n ≤ 1 → Pin.mean s ρ n 0 ≤ A := by
  filter_upwards [stages,bill_total,net_payment,eventually_gt_atTop 0] with s a b c hs
  obtain ⟨B,r,q,p,f,hp,m,pb,g⟩ := a
  have e : 100000 ≤ B := g.exists.choose_spec.1.base
  obtain ⟨k,v⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (2*tariff B))).exists
  change 2*tariff B ≤ 2^k at v
  obtain ⟨i,y⟩ := b k
  obtain ⟨D,_,y'⟩ := y B
  obtain ⟨j,z⟩ := c _ (network_slow e r s p)
  refine ⟨q+i+j,|priceRate B r s p D|+97,by positivity,?_⟩
  intro a u
  filter_upwards [g,y' a u,z,last_end,eventually_ge_atTop 3,storm_small B r s p,
    logSide_top.eventually (eventually_ge_atTop 1)] with n h x t ell n₀ sm h'
  intro ρ w e₁ e₂
  have l := (pow_le_pow_right₀ h' (show q ≤ q+i+j by omega)).trans e₁
  have k₁ := x ρ ((pow_le_pow_right₀ h' (show i ≤ q+i+j by omega)).trans e₁) ⟨w.1.le,w.2⟩ e₂
  have t₁ := t ρ w ((pow_le_pow_right₀ h' (show j ≤ q+i+j by omega)).trans e₁)
  refine poisson_upper hs hp (by linarith) ?_ t₁
  filter_upwards [h.2.2,k₁] with m' a' g'
  obtain ⟨b₁,b₂,b₃,L,⟨l',o⟩,w₁⟩ := a'
  obtain ⟨v₁,v₂,v₃⟩ := w₁ ρ l w.2
  exact mesh_mean h.1 f h.2.1 pb n₀ ell v hs hp m b₁ b₂ b₃ o sm v₁
    ((v₂ k 0 0).trans (g' 0)) v₃


open Marks
theorem upper_scales :
    ∀ᶠ s : ℝ in atTop, ∃ A : ℝ, 0 < A ∧
      (∀ᶠ n in atTop, coeff s n ≤ A) ∧
      (∀ᶠ q in atTop, ∀ᶠ n in atTop, Pin.mean s (pinRate q n) n 0 ≤ A) ∧
      (∀ᶠ m : ℕ in atTop, Pin.mean s (1/m) (m^8) 0 ≤ A) ∧
      (∀ᶠ m : ℕ in atTop, Abel.geometric (rawSecond s) m ≤ A) := by
  filter_upwards [uniform_mean,bern_sampled,Pin.diagonal_compare] with s f w d
  obtain ⟨i,A,e,b⟩ := f
  have v : ∀ᶠ q in atTop, ∀ᶠ n in atTop, Pin.mean s (pinRate q n) n 0 ≤ A := by
    filter_upwards [logRank_large (slow_log.pow i)] with q t
    filter_upwards [t,rate_mem q,low_density q,b 1 (by decide)] with n a p h z
    exact z _ p (by rw [pinRate,div_mul_cancel₀ _ (V_pos n).ne']; exact a) h
  have o : ∀ᶠ m : ℕ in atTop, m^8 ≤ m^8 := Eventually.of_forall fun _ => le_rfl
  obtain ⟨c,z⟩ := Pin.diagonal_window o
  have y : ∀ᶠ m : ℕ in atTop, Pin.mean s (1/m) (m^8) 0 ≤ A := by
    filter_upwards [z,wide_density,c.eventually (slow_log.pow i).lt_side,
      c.eventually (b 9 (by decide))] with m r h a t
    exact t _ r.1 ((le_abs_self _).trans (a.le.trans r.2)) h
  obtain ⟨q,h,p⟩ := (v.and w.1.limit).exists
  refine ⟨A+1,by positivity,?_,v.mono fun q z => z.mono fun _ k => k.trans (by linarith),
    y.mono fun _ k => k.trans (by linarith),?_⟩
  · filter_upwards [h,p.eventually (le_mem_nhds (by norm_num : (-1:ℝ) < 0))] with n h' t
    linarith
  filter_upwards [y,(d _ o).eventually (le_mem_nhds (by norm_num : (-1:ℝ) < 0))] with n h' t
  linarith


end Conduct
end Gap

end PD3
