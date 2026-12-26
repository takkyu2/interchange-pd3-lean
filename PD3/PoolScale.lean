module

public import PD3.PoolDouble
public import PD3.PoolFiltered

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

theorem choose_windows (ha : 0 < a) (b : ℝ) (A : ℕ → ℕ) (q : ℕ) :
    ∃ (K : ℕ) (U R : ℕ → ℕ), 6*b^2 < K*a^2 ∧
      (∀ j, q ≤ R j) ∧ (∀ j, U j ≤ U (j+1)) ∧
      (∀ j, A (R j) + 2 * R j ≤ U (j+1)) ∧
      ∀ j, (2*((2*U j:ℕ):ℝ)+1)*b^2 ≤ R j*a^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (6*b^2/a^2)
  have p (n : ℕ) : ∃ r : ℕ, q ≤ r ∧ (2*((2*n:ℕ):ℝ)+1)*b^2 ≤ r*a^2 := by
    obtain ⟨m,h⟩ := exists_nat_gt ((2*((2*n:ℕ):ℝ)+1)*b^2/a^2)
    exact ⟨max q m,le_max_left ..,
      ((div_lt_iff₀ (by positivity)).mp h).le.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right q m) (by positivity))⟩
  choose f hf hg using p
  let U := fun i => Nat.rec (motive := fun _ => ℕ) 0 (fun _ x => x + (A (f x) + 2*f x)) i
  exact ⟨k,U,f ∘ U,(div_lt_iff₀ (by positivity)).mp hk,fun j => hf _,
    fun j => Nat.le_add_right (U j) _,fun j => Nat.le_add_left _ (U j),fun j => hg _⟩

theorem finite_windows (ha : 0 < a) (hb : 0 ≤ b) (A : ℕ → ℕ) (q : ℕ) :
    ∃ N : ℕ, ∀ {n l : ℕ}, N ≤ n → N ≤ l →
    ∀ (s ρ σ p : ℝ) (m : ℕ) (f : Both n l s m → ℝ)
        (ok : ℕ → Both n l s m → Prop),
      (∀ i, norm₁ (pooled n l s ρ σ p m) (slope walk f i - clip b ∘ slope walk f i) ≤ a) →
      (∀ R, q ≤ R → R ≤ N → b * (pooled n l s ρ σ p m).prob (fun x => ¬ok R x) ≤ a) →
      ∃ R, q ≤ R ∧ R ≤ N ∧ 2*A R < side n ∧ 2*A R < side l ∧
        ∀ z, Close R 0 z → norm₁ (pooled n l s ρ σ p m)
          (filtered (pooled n l s ρ σ p m) (view walk rawAt (A R)) (ok R)
            sign (fun x => f (walk z x) - f x)) ≤ 48*R*a := by
  obtain ⟨K,U,R,c,d,h,v,r⟩ := choose_windows ha b A q
  let N := (range K).sup (fun j => 2*(U j+R j+A (R j)))
  refine ⟨N,fun {n l} g j s ρ σ p m f ok e t => ?_⟩
  have w (i : ℕ) (hi : i < K) : 2*(U i+R i+A (R i)) ≤ N := le_sup (f :=
    fun j => 2*(U j+R j+A (R j))) (mem_range.mpr hi)
  obtain ⟨i,hi,y⟩ := paired_flat ρ σ p U (A ∘ R) R
    (K := K) (fun i z => by have := w i z; unfold side; constructor <;> omega)
    (fun _ _ => h _) (fun _ _ => v _) f hb e ha.le (fun _ _ => r _) c
  have b₀ := w i hi
  refine ⟨R i,d _,by omega,by unfold side;omega,by unfold side;omega,fun z k => ?_⟩
  exact project_flat _ walk_preserves (fun x _ => sign_abs x) hb e (t (R i) (d _) (by omega))
    ha.le k (y z k)

end Gap.Pool

end PD3
