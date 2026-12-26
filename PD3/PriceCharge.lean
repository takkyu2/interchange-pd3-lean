module

public import PD3.PriceCapital

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Harmonic (Vertex around moving)

open CurrentBand Canopy Wind Marks
namespace Price
variable {q e h i : ℕ} {β ε δ : ℝ} {w : ℕ → ℝ}
set_option synthInstance.maxSize 1024

variable {f g : draw n s m → ℝ} {a b c : ℝ}

def Assessed (A : Setup) (l : List (Indices 3 n s m)) (ρ : ℝ) (f : draw n s m → ℝ)
    (c ε : ℝ) :=
  ∃ g r : draw n s m → ℝ, (∀ o, 0 ≤ g o) ∧ (∀ o, 0 ≤ r o) ∧
    (∀ o, Pool.usable A l o → f o ≤ V n * g o + r o) ∧
    (lot n s ρ A.p m).E (fun o => (g o)^4) ≤ c ∧
    (lot n s ρ A.p m).E r ≤ ε * V n

theorem Assessed.add (x : Assessed A l ρ f a ε) (y : Assessed A l ρ g b δ) :
    Assessed A l ρ (fun o => f o + g o) (8*(a+b)) (ε+δ) := by
  obtain ⟨u,v,p,q,w,i,j⟩ := x
  obtain ⟨U,W,P,Q,K,I,J⟩ := y
  refine ⟨fun o => u o + U o, fun o => v o + W o, fun _ => add_nonneg (p _) (P _),
    fun _ => add_nonneg (q _) (Q _),fun o h => (add_le_add (w o h) (K o h)).trans_eq
      (by ring),?_,?_⟩
  · apply le_trans (Law.mono _ fun _ => plus_four ..)
    rw [Law.const_mul,Law.add]
    exact mul_le_mul_of_nonneg_left (add_le_add i I) (by norm_num)
  rw [Law.add,add_mul]
  exact add_le_add j J

theorem Assessed.scale (x : Assessed A l ρ f a ε) (z : 0 ≤ c) :
    Assessed A l ρ (fun o => f o*c) (c^4*a) (c*ε) := by
  obtain ⟨u,v,p,q,w,i,j⟩ := x
  refine ⟨fun o => c*u o,fun o => c*v o,fun _ => mul_nonneg z (p _),
    fun _ => mul_nonneg z (q _),fun o h =>
    (mul_le_mul_of_nonneg_right (w o h) z).trans_eq (by ring),?_,?_⟩
  · simp only [mul_pow,Law.const_mul]
    exact mul_le_mul_of_nonneg_left i (by positivity)
  rw [Law.const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left j z

theorem Assessed.change (x : Assessed A l ρ f a ε)
    (z : ∀ o, Pool.usable A l o → g o ≤ f o) (p : ε ≤ δ) :
    Assessed A l ρ g a δ := by
  obtain ⟨u,v,j,q,w,i,k⟩ := x
  exact ⟨u,v,j,q,fun o h => (z o h).trans (w o h),i,
    k.trans (mul_le_mul_of_nonneg_right p (V_pos n).le)⟩

theorem tiny (p : ∀ o, 0 ≤ f o) (q : (lot n s ρ A.p m).E f ≤ ε * V n) :
    Assessed A l ρ f 0 ε := by
  exact ⟨fun _ => 0,f,fun _ => le_rfl,p,fun o _ => by simp,
    by rw [Law.const];norm_num,q⟩

theorem exp_four {Y : Type} [Fintype Y] (P : Law Y) (f : Y → ℝ) :
    (P.E f)^4 ≤ P.E (fun x => f x ^ 4) := by
  simp only [show (4:ℕ) = 2*2 by decide,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (exp_square ..) 2).trans (exp_square ..)

theorem volume_charge (u : Root n s m → ℝ) (x : ∀ v, 0 ≤ u v)
    (y : ∀ o, Pool.usable A l o → f o ≤ ∑ i, u (o,i))
    (w : (lot n s ρ A.p m).E (fun o => ∑ i, u (o,i)^4) ≤ V n * c) :
    Assessed A l ρ f c 0 := by
  have v := V_pos n
  refine ⟨spatial u,fun _ => 0,fun o => div_nonneg (sum_nonneg fun _ _ => x _) v.le,
    fun _ => le_rfl,fun o a => ?_,?_,by rw [Law.const,zero_mul]⟩
  · rw [spatial,mul_div_cancel₀ _ v.ne',add_zero]
    exact y o a
  simp only [spatial_eq]
  apply le_trans (Law.mono _ fun o => exp_four _ (fun i => u (o,i)))
  simp only [uniform_E,vol_eq,div_eq_mul_inv,Law.mul_const]
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀' v).mpr w

end Price
end Gap.Sync

end PD3
