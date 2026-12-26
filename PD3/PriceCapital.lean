module

public import PD3.PriceRare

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

def RichFinance (s : ℝ) (A : Setup) (b : ℝ) (q : ℕ) :=
  0 < s ∧ 100000 ≤ A.B ∧ 0 < A.p ∧ A.p ≤ 1/2 ∧ 0 < b ∧
  (∀ e : ℕ, 0 < e → ∀ᶠ n in atTop, ∀ ρ, Region e q n ρ →
    ∀ᶠ m in atTop, ∃ l : List (Indices 3 n s m), Rich A.B A.p ρ l ∧ Funded A b ρ l) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ e : ℕ, 0 < e →
    ∀ᶠ n in atTop, ∀ ρ, Region e q n ρ → ∀ᶠ m in atTop, ∀ i : Fin 3,
      Conduct.bill A.B A.k h n s ρ i m ≤ ε * V n

set_option maxHeartbeats 650000 in
theorem rich_finance :
    ∀ᶠ s : ℝ in atTop, ∃ (A : Setup) (b : ℝ) (q : ℕ), RichFinance s A b q := by
  filter_upwards [rich_stages,bill_total,bill_tail,net_control,eventually_gt_atTop 0]
    with s a c tail g hs
  obtain ⟨B,r,q,p,f,hp,m,pb,j⟩ := a
  have e : 100000 ≤ B := j.exists.choose_spec.1.base
  obtain ⟨k,v⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (2*tariff B))).exists
  change 2*tariff B ≤ 2^k at v
  let A : Setup := ⟨B,r,k,p⟩
  obtain ⟨i,y⟩ := c k
  obtain ⟨D,_,y'⟩ := y B
  obtain ⟨t,tl⟩ := tail k
  obtain ⟨o,oo⟩ := g A e hp (by change p ≤ 1;linarith)
  let W := spending A s D
  let b := |W| + |credit A s W| + 1
  refine ⟨A,b,q+i+o+t,hs,e,hp,m,by unfold b;positivity,?_,?_⟩
  · intro d u
    filter_upwards [j,y' d u,oo,last_end,eventually_ge_atTop 3,
      logSide_top.eventually (eventually_ge_atTop 1)] with n h x z ell n₀ h'
    rintro ρ ⟨w,e₁,e₂⟩
    have L := (pow_le_pow_right₀ h' (show q ≤ q+i+o+t by omega)).trans e₁
    have k₁ := x ρ ((pow_le_pow_right₀ h' (show i ≤ q+i+o+t by omega)).trans e₁) ⟨w.1.le,w.2⟩ e₂
    have t₁ := z ρ w ((pow_le_pow_right₀ h' (show o ≤ q+i+o+t by omega)).trans e₁)
    filter_upwards [h.2.2,k₁,t₁] with m' a' g' ne
    obtain ⟨b₁,b₂,b₃,l,ord,w₁⟩ := a'
    obtain ⟨v₁,v₂,ri,v₃⟩ := w₁ ρ L w.2
    have r₁ : Ready A l := ⟨h.1,f,h.2.1,pb,n₀,ell,v,hs,hp,m,b₁,ord⟩
    have v₄ (d : Fin 3) := spend_bound h' r₁ b₂ b₃ v₃ ne ((v₂ k 0 d).trans (g' d))
    refine ⟨l,ri,r₁,b₂,b₃,by rw [missed_eq];exact v₁,v₃,ne,v₂ k,fun d =>
      (v₄ d).trans (mul_le_mul_of_nonneg_left ?_ (V_pos n).le),fun d =>
      (provision_mean r₁ b₂ b₃ v₃ (v₄ d)).trans (mul_le_mul_of_nonneg_left ?_ (V_pos n).le)⟩
    · change W ≤ b
      unfold b
      linarith [le_abs_self W,abs_nonneg (credit A s W)]
    · change credit A s W ≤ b
      unfold b
      linarith [le_abs_self (credit A s W),abs_nonneg W]
  intro ε e₀
  filter_upwards [tl B ε e₀] with h t'
  intro d u
  filter_upwards [t' d u,logSide_top.eventually (eventually_ge_atTop 1)] with n j₁ h'
  rintro ρ ⟨w,e₁,e₂⟩
  exact j₁ ρ ((pow_le_pow_right₀ h' (show t ≤ q+i+o+t by omega)).trans e₁) ⟨w.1.le,w.2⟩ e₂
theorem RichFinance.basic (g : RichFinance s A β q) : Finance s A β q := by
  obtain ⟨h,r,u,x,j,v,f⟩ := g
  refine ⟨h,r,u,x,j,?_,f⟩
  intro e d
  filter_upwards [v e d] with n t
  intro ρ a
  filter_upwards [t ρ a] with m z
  obtain ⟨l,_,k⟩ := z
  exact ⟨l,k⟩

theorem RichFinance.exists_rich (g : RichFinance s A β q) :
    ∀ᶠ n in atTop, ∀ ρ, Region 1 q n ρ → ∀ᶠ m in atTop,
      ∃ l : List (Indices 3 n s m), Rich A.B A.p ρ l ∧ Funded A β ρ l :=
  g.2.2.2.2.2.1 1 zero_lt_one

def Suitable (s : ℝ) (A : Setup) (b : ℝ) (q : ℕ) :=
  Matched s A b q ∧ Long s ∧ Quiet s ∧ Precise s ∧
    ∀ᶠ n in atTop, ∀ ρ, Region 1 q n ρ → ∀ᶠ m in atTop,
      ∃ l : List (Indices 3 n s m), Rich A.B A.p ρ l ∧ Funded A b ρ l

theorem suitable :
    ∀ᶠ s : ℝ in atTop, ∃ (A : Setup) (b : ℝ) (q : ℕ), Suitable s A b q := by
  filter_upwards [rich_finance,clear_boxes,long,quiet,precise] with s f c i j m
  obtain ⟨A,b,r,y₀⟩ := f
  have y := y₀.basic
  obtain ⟨k,t⟩ := c
  have p := y.2.2.1
  have z := y.2.2.2.1
  refine ⟨A,b,r+k,⟨raise_finance y (by omega),?_⟩,i,j,m,?_⟩
  swap
  · filter_upwards [y₀.exists_rich,logSide_top.eventually (eventually_ge_atTop 1)] with n v w
    exact fun ρ a => v ρ (weaker a w (by omega))
  intro ε h R
  have q : 0 < ε/3 := by positivity
  obtain ⟨D,g⟩ := t (r+k) (by omega) A.p p (by linarith) _ q R
  refine ⟨D,fun e => ?_⟩
  have j := count_pos R
  filter_upwards [g e,missed_small A q,density_small e (div_pos q j)] with n f₁ f₂ f₃
  intro ρ u
  filter_upwards [f₁ ρ u] with m v
  intro l w
  apply (sound_bound w u.1 D v).trans
  linarith only [f₂,(le_div_iff₀ j).mp (f₃ _ u.2.2)]
end Price
end Gap.Sync

end PD3
