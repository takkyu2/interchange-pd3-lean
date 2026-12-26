module

public import PD3.PoolProjection

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Pool

open Toth34 Toth34.Readers
variable {Ω A B C : Type} [Fintype Ω] (P : Law Ω) {F : Ω → A} {G : Ω → B}
  {H : Ω → C} {f g : Ω → ℝ} {x y : Ω} {a b t : ℝ}

theorem score_mono (h : Refines G F) (f : Ω → ℝ) :
    score P F f ≤ score P G f := by
  apply sub_nonneg.mp
  rw [← pythagoras P h]
  exact P.nonneg_E fun _ => sq_nonneg _

theorem avg_tower (h : Refines G F) (f : Ω → ℝ) :
    avg P F (avg P G f) = avg P F f := by
  funext x
  have l : Refines G (fun y => ind (F y = F x)) := by
    intro u v e
    simp only [h e]
  unfold avg Law.cond
  exact congrArg (· / P.prob (fun y => F y = F x)) (pull P l f)

def Preserves (s : Ω → Ω) := ∀ f, P.E (fun x => f (s x)) = P.E f

theorem avg_shift {s : Ω → Ω} (h : Preserves P s) (F : Ω → A) (f : Ω → ℝ) :
    avg P (F ∘ s) (f ∘ s) = avg P F f ∘ s := by
  funext x
  simp only [comp_apply,avg,Law.cond,Law.prob]
  rw [h (fun y => ind (F y = F (s x)) * f y), h (fun y => ind (F y = F (s x)))]

def norm₁ (f : Ω → ℝ) := P.E fun x => |f x|

theorem norm_shift {s : Ω → Ω} (h : Preserves P s) (f : Ω → ℝ) :
    norm₁ P (f ∘ s) = norm₁ P f := h (fun x => |f x|)

theorem norm_triangle (f g : Ω → ℝ) :
    norm₁ P (fun x => f x + g x) ≤ norm₁ P f + norm₁ P g := by
  unfold norm₁
  rw [← Law.add]
  exact P.mono fun _ => abs_add_le ..

theorem norm_sub (f g : Ω → ℝ) :
    norm₁ P f ≤ norm₁ P (fun x => f x - g x) + norm₁ P g := by
  simpa only [sub_add_cancel] using norm_triangle P (fun x => f x - g x) g

theorem predict {s : Ω → Ω} (p : Preserves P s) (h : Refines G F)
    (l : Refines (G ∘ s) H) (f : Ω → ℝ) (ha : 0 ≤ a)
    (m : score P G f - score P F f ≤ a^2) :
    norm₁ P (avg P H (f ∘ s) - avg P H (avg P F f ∘ s)) ≤ a := by
  have t : avg P H (f ∘ s) = avg P H (avg P G f ∘ s) := by
    rw [← avg_shift P p,avg_tower P l]
  rw [t,show avg P H (avg P G f ∘ s) - avg P H (avg P F f ∘ s) =
    avg P H ((avg P G f - avg P F f) ∘ s) from (avg_sub P H _ _).symm]
  refine (avg_contract P H _).trans ?_
  change norm₁ P (_ ∘ s) ≤ a
  rw [norm_shift P p]
  refine le_of_sq_le_sq ((exp_rms P _).trans ?_) ha
  simp only [Pi.sub_apply,pythagoras P h]
  exact m

theorem norm_list {ι : Type} (L : Finset ι) (f : ι → Ω → ℝ) :
    norm₁ P (fun x => ∑ i ∈ L, f i x) ≤ ∑ i ∈ L, norm₁ P (f i) := by
  unfold norm₁
  rw [← Law.sum]
  exact P.mono fun _ => abs_sum_le_sum_abs ..

theorem avg_list {ι : Type} (F : Ω → A) (L : Finset ι) (f : ι → Ω → ℝ) :
    avg P F (fun x => ∑ i ∈ L, f i x) = fun x => ∑ i ∈ L, avg P F (f i) x := by
  funext x
  simp only [avg,Law.cond,mul_sum,Law.sum,div_eq_mul_inv,sum_mul]

theorem forecast {ι : Type} (L : Finset ι) (s : ι → Ω → Ω)
    (p : ∀ i ∈ L, Preserves P (s i)) (h : Refines G F)
    (l : ∀ i ∈ L, Refines (G ∘ s i) H) (f : Ω → ℝ) (ha : 0 ≤ a)
    (m : score P G f - score P F f ≤ a^2) :
    norm₁ P (avg P H (fun x => ∑ i ∈ L, f (s i x))) ≤
      L.card * a + norm₁ P (fun x => ∑ i ∈ L, avg P F f (s i x)) := by
  refine (norm_sub P _ (avg P H (fun x => ∑ i ∈ L, avg P F f (s i x)))).trans
    (add_le_add ?_ (avg_contract ..))
  simp only [avg_list,← sum_sub_distrib]
  refine (norm_list P L (fun i => avg P H (f ∘ s i) - avg P H (avg P F f ∘ s i))).trans ?_
  exact (sum_le_sum (s := L) fun i hi => predict P (p i hi) h (l i hi) f ha m).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

theorem norm_mul (a : ℝ) (f : Ω → ℝ) :
    norm₁ P (fun x => a * f x) = |a| * norm₁ P f := by
  simp only [norm₁,abs_mul,Law.const_mul]

theorem norm_nn (f : Ω → ℝ) : 0 ≤ norm₁ P f := P.nonneg_E fun _ => abs_nonneg _

end Gap.Pool

end PD3
