module

public import PD3.PoolRates

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Pool

open Toth34.Route Toth34.Grid Conduct Canopy Wind Slots MeshLift Current
set_option synthInstance.maxSize 512
variable {n m R : ℕ} {s ρ a b : ℝ} {l : List (Indices 3 n s m)} {o : draw n s m}

variable {A : Setup} {i : Fin 3}

open Harmonic (clip)
variable {t G : ℕ} {L : List (Indices 3 t s m)} {σ δ : ℝ}

def profile (A : Setup) (l : List (Indices 3 n s m)) (L : List (Indices 3 t s m))
    (i : Fin 3) : Both n t s m → ℝ := Sum.elim (anchor A l i) (anchor A L i)

theorem profile_clip (u : Funded A b ρ l) (v : Funded A b σ L) (i d : Fin 3) (ha : 0 < a) :
    norm₁ (pooled n t s ρ σ A.p m)
      (slope walk (profile A l L i) d - clip (1/a^7) ∘ slope walk (profile A l L i) d) ≤
        a * (b+1) := by
  have x := anchor_clip u.1 i d ρ ha (u.2.2.2.2.2.2.2.2 i)
  have y := anchor_clip v.1 i d σ ha (v.2.2.2.2.2.2.2.2 i)
  rw [norm₁,pooled,half_E]
  exact div_le_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr
    ((add_le_add x y).trans_eq (by ring))

def Flat (P : Law (Both n t s m)) (F : Both n t s m → ℝ)
    (ok : Both n t s m → Prop) (R G : ℕ) (δ : ℝ) :=
  2*G < side n ∧ 2*G < side t ∧
  ∀ z, Close R 0 z → norm₁ P
    (filtered P (view walk rawAt G) ok sign (fun x => F (walk z x) - F x)) ≤ 48*R*δ

def Windows (A : Setup) (b δ ε : ℝ) :=
  ∀ (H : ℕ → ℕ) (r : ℕ), ∃ N : ℕ, ∀ {n t : ℕ}, N ≤ n → N ≤ t →
    ∀ {s ρ σ : ℝ} {m : ℕ} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)},
    Funded A b ρ l → Funded A b σ L → ∀ (i : Fin 3) (ok : ℕ → Both n t s m → Prop),
    (∀ R, r ≤ R → R ≤ N → (pooled n t s ρ σ A.p m).prob (fun x => ¬ok R x) ≤ ε) →
    ∃ R, r ≤ R ∧ R ≤ N ∧ Flat (pooled n t s ρ σ A.p m) (profile A l L i) (ok R) R (H R) δ

theorem profile_windows (A : Setup) (hb : 0 < b) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ Windows A b δ ε := by
  let a := δ / (b+1)
  have p : 0 < a := by unfold a;positivity
  let c := 1 / a^7
  have v : 0 < c := by unfold c;positivity
  refine ⟨δ/c,by positivity,fun H r => ?_⟩
  obtain ⟨N,h⟩ := finite_windows hd v.le H r
  refine ⟨N,fun {n t} g j {s ρ σ m l L} u w i ok e =>
    h g j s ρ σ A.p m (profile A l L i) ok (fun d =>
      (profile_clip u w i d p).trans_eq (div_mul_cancel₀ _ (by positivity))) ?_⟩
  intro R o y
  rw [mul_comm]
  exact (le_div_iff₀ v).mp (e R o y)

theorem sublinear :
    ∀ᶠ s : ℝ in atTop, ∃ (A : Setup) (b : ℝ) (q : ℕ),
      Finance s A b q ∧ ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ Windows A b δ ε := by
  filter_upwards [finance] with s y
  obtain ⟨A,b,q,h⟩ := y
  exact ⟨A,b,q,h,fun _ d => profile_windows A h.2.2.2.2.1 d⟩

end Gap.Pool

end PD3
