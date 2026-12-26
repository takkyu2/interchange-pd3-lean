module

public import PD3.MatchPhysical

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Pool
open Toth34.Route Toth34.Grid Toth34.Slots Conduct MeshLift Current.Resol
set_option synthInstance.maxSize 512
variable {s p q ρ σ : ℝ} {n l m R M N : ℕ} {u v z : Vec} {x y : Point 3 n}
variable {a b : ℝ} {K : ℕ}
open Harmonic (clip)

theorem tag_flat (ρ σ p : ℝ) (U H R : ℕ → ℕ)
    (w : ∀ j < K, 2*(U j+R j) < side n ∧ 2*(U j+R j) < side l)
    (h : ∀ j < K, U j ≤ U (j+1)) (v : ∀ j < K, H j + 2*R j ≤ U (j+1))
    (f : Both n l s m → ℝ) {τ : Both n l s m → ℝ} (ht : Invariant walk τ) (h₁ : ∀ x, |τ x| ≤ 1)
    (hb : 0 ≤ b)
    (e : ∀ i, norm₁ (pooled n l s ρ σ p m) (slope walk f i - clip b ∘ slope walk f i) ≤ a)
    (ha : 0 ≤ a)
    (r : ∀ j < K, (2*((2*U j:ℕ):ℝ)+1)*b^2 ≤ (R j)*a^2)
    (y : 6*b^2 < K*a^2) :
    ∃ j < K, ∀ z, Close (R j) 0 z →
      norm₁ (pooled n l s ρ σ p m) (Pool.cov (pooled n l s ρ σ p m)
        (view walk rawAt (H j)) τ (fun x => f (walk z x) - f x)) ≤ 24*(R j)*a :=
  flat_level _ walk_preserves (fun j => view walk rawAt (U j))
    (fun j => view walk rawAt (H j)) R (fun j => 2*U j)
    (fun j k i => window_mix ρ σ p (w j k).1 (w j k).2 i b a)
    (fun j k => enlarge _ _ (h j k))
    (fun j k => translate_view _ (walk_preserves (ρ := ρ) (σ := σ) (p := p)) _ (v j k)) f hb e ha r
    ht (fun x _ => h₁ x) y

theorem tag_windows (ha : 0 < a) (hb : 0 ≤ b) (A : ℕ → ℕ) (q : ℕ) :
    ∃ N : ℕ, ∀ {n l : ℕ}, N ≤ n → N ≤ l →
    ∀ (s ρ σ p : ℝ) (m : ℕ) (f : Both n l s m → ℝ)
        (ok : ℕ → Both n l s m → Prop) (τ : Both n l s m → ℝ),
      Invariant walk τ → (∀ x, |τ x| ≤ 1) →
      (∀ i, norm₁ (pooled n l s ρ σ p m) (slope walk f i - clip b ∘ slope walk f i) ≤ a) →
      (∀ R, q ≤ R → R ≤ N → b * (pooled n l s ρ σ p m).prob (fun x => ¬ok R x) ≤ a) →
      ∃ R, q ≤ R ∧ R ≤ N ∧ 2*A R < side n ∧ 2*A R < side l ∧
        ∀ z, Close R 0 z → norm₁ (pooled n l s ρ σ p m)
          (filtered (pooled n l s ρ σ p m) (view walk rawAt (A R)) (ok R)
            τ (fun x => f (walk z x) - f x)) ≤ 48*R*a := by
  obtain ⟨K,U,R,c,d,h,v,r⟩ := choose_windows ha b A q
  let N := (range K).sup (fun j => 2*(U j+R j+A (R j)))
  refine ⟨N,fun {n l} g j s ρ σ p m f ok τ ht h₁ e t => ?_⟩
  have w (i : ℕ) (hi : i < K) : 2*(U i+R i+A (R i)) ≤ N := le_sup (f :=
    fun j => 2*(U j+R j+A (R j))) (mem_range.mpr hi)
  obtain ⟨i,hi,y⟩ := tag_flat ρ σ p U (A ∘ R) R
    (K := K) (fun i z => by have := w i z; unfold side; constructor <;> omega)
    (fun _ _ => h _) (fun _ _ => v _) f ht h₁ hb e ha.le (fun _ _ => r _) c
  have b₀ := w i hi
  refine ⟨R i,d _,by omega,by unfold side;omega,by unfold side;omega,fun z k => ?_⟩
  exact project_flat _ walk_preserves (fun x _ => h₁ x) hb e (t (R i) (d _) (by omega))
    ha.le k (y z k)

variable {t : ℕ} {δ : ℝ}
def TagFlat (P : Law (Both n t s m)) (F : Both n t s m → ℝ)
    (tag : Both n t s m → ℝ) (ok : Both n t s m → Prop) (R G : ℕ) (δ : ℝ) :=
  2*G < side n ∧ 2*G < side t ∧
  ∀ z, Close R 0 z → norm₁ P
    (filtered P (view walk rawAt G) ok tag (fun x => F (walk z x) - F x)) ≤ 48*R*δ

def TagWindows (A : Setup) (b δ ε : ℝ) :=
  ∀ (H : ℕ → ℕ) (r : ℕ), ∃ N : ℕ, ∀ {n t : ℕ}, N ≤ n → N ≤ t →
    ∀ {s ρ σ : ℝ} {m : ℕ} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)},
    Funded A b ρ l → Funded A b σ L → ∀ (i : Fin 3) (tag : Both n t s m → ℝ),
    Invariant walk tag → (∀ x, |tag x| ≤ 1) → ∀ (ok : ℕ → Both n t s m → Prop),
    (∀ R, r ≤ R → R ≤ N → (pooled n t s ρ σ A.p m).prob (fun x => ¬ok R x) ≤ ε) →
    ∃ R, r ≤ R ∧ R ≤ N ∧ TagFlat (pooled n t s ρ σ A.p m) (profile A l L i) tag (ok R) R (H R) δ

theorem tag_profile (A : Setup) (hb : 0 < b) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ TagWindows A b δ ε := by
  let a := δ / (b+1)
  have p : 0 < a := by unfold a;positivity
  let c := 1 / a^7
  have v : 0 < c := by unfold c;positivity
  refine ⟨δ/c,by positivity,fun H r => ?_⟩
  obtain ⟨N,h⟩ := tag_windows hd v.le H r
  refine ⟨N,fun {n t} g j {s ρ σ m l L} u w i tag ht h₁ ok e =>
    h g j s ρ σ A.p m (profile A l L i) ok tag ht h₁ (fun d =>
      (profile_clip u w i d p).trans_eq (div_mul_cancel₀ _ (by positivity))) ?_⟩
  intro R o y
  rw [mul_comm]
  exact (le_div_iff₀ v).mp (e R o y)

end Gap.Pool

end PD3
