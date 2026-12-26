module

public import PD3.Lift

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real

/-- Distinct chronological words. There is no quotient by their final permutation. -/
def words (F : Finset Bond3) : ℕ → Finset (List Bond3)
  | 0 => {[]}
  | k+1 => (F ×ˢ words F k).image (fun p => p.1 :: p.2)

theorem mem_words {F : Finset Bond3} {k : ℕ} {w : List Bond3} :
    w ∈ words F k ↔ w.length = k ∧ ∀ e ∈ w, e ∈ F := by
  induction k generalizing w with
  | zero => cases w <;> simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons e w =>
      simp [words,ih]
      tauto

theorem sum_words (F : Finset Bond3) (k : ℕ) {A : Type*} [AddCommMonoid A]
    (f : List Bond3 → A) :
    ∑ w ∈ words F (k+1), f w = ∑ e ∈ F, ∑ w ∈ words F k, f (e::w) := by
  rw [words,sum_image,Finset.sum_product]
  rintro ⟨x,p⟩ _ ⟨y,q⟩ _ h
  exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

def block (s : ℝ) (n k : ℕ) : Set Ω :=
  {ω | (history s n ω).length = k}

theorem block_eq (s : ℝ) (n k : ℕ) :
    block s n k = ⋃ w ∈ words (bonds 3 n) k, {ω | history s n ω = w} := by
  ext ω
  simp [block,mem_words]
  exact fun _ _ _ => history_support s n ω _

theorem block_measurable (s : ℝ) (n k : ℕ) :
    MeasurableSet (block s n k) := by
  rw [block_eq]
  exact MeasurableSet.biUnion (countable_toSet _) (fun _ _ => Period.measurable_ordered ..)

theorem block_integral {s : ℝ} (hs : 0 < s) (n k : ℕ) (f : List Bond3 → ℝ) :
    IntegrableOn (fun ω => f (history s n ω)) (block s n k) (law 3 s) ∧
    (∫ ω in block s n k, f (history s n ω) ∂law 3 s) =
     exp (-((bonds 3 n).card:ℝ)*s) * s^k / k.factorial *
       ∑ w ∈ words (bonds 3 n) k, f w := by
  let B := fun w => {ω | history s n ω = w}
  have hm (w) : MeasurableSet (B w) := Period.measurable_ordered ..
  have hh (w) : Set.EqOn (fun ω => f (history s n ω)) (fun _ => f w) (B w) :=
    fun _ h => congrArg f h
  have h (w) (_ : w ∈ words (bonds 3 n) k) :
      IntegrableOn (fun ω => f (history s n ω)) (B w) (law 3 s) :=
    (integrableOn_congr_fun (hh w) (hm w)).mpr (integrable_const _)
  rw [block_eq]
  refine ⟨integrableOn_finset_iUnion.mpr h,?_⟩
  rw [integral_biUnion_finset _ (s := B) (fun w _ => hm w) _ h,mul_sum]
  · refine sum_congr rfl fun w hw => ?_
    rw [setIntegral_congr_fun (hm w) (hh w),setIntegral_const,
      show (law 3 s).real (B w) = _ from Period.full_law s hs _ _ (mem_words.mp hw).2,
      (mem_words.mp hw).1,smul_eq_mul]
  intro i _ j _ hij
  exact Set.disjoint_left.mpr fun _ a b => hij (a.symm.trans b)

/-- General exponential formula for a nonnegative statistic on one period. -/
theorem word_series {s : ℝ} (hs : 0 < s) (n : ℕ) (f : List Bond3 → ℝ)
    (hf : ∀ w, 0 ≤ f w) (c : ℝ)
    (h : ∀ k, ∑ w ∈ words (bonds 3 n) k, f w = (((bonds 3 n).card:ℝ) + c) ^ k) :
    Integrable (fun ω => f (history s n ω)) (law 3 s) ∧
      (∫ ω, f (history s n ω) ∂law 3 s) = exp (s*c) := by
  let m := ((bonds 3 n).card:ℝ)
  have all : (⋃ k, block s n k) = Set.univ := by ext; simp [block]
  have a : HasSum (fun k => ∫ ω in block s n k, f (history s n ω) ∂law 3 s) (exp (s*c)) := by
    have t := (NormedSpace.expSeries_div_hasSum_exp (s*(m+c))).mul_left (exp (-m*s))
    rw [Real.exp_eq_exp_ℝ.symm,← exp_add,show -m*s + s*(m+c) = s*c by ring] at t
    apply t.congr_fun
    intro k
    rw [(block_integral hs n k f).2,h]
    change exp (-m*s)*s^k/(k.factorial:ℝ)*(m+c)^k = exp (-m*s) * ((s*(m+c))^k / _)
    rw [mul_pow]
    ring
  have e : IntegrableOn (fun ω => f (history s n ω)) (⋃ k, block s n k) (law 3 s) := by
    apply integrableOn_iUnion_of_summable_integral_norm (fun k => (block_integral hs n k f).1)
    simp only [Real.norm_eq_abs,abs_of_nonneg (hf _)]
    exact a.summable
  have d : Pairwise (Disjoint on block s n) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ p q => hij (p.symm.trans q)
  have r := hasSum_integral_iUnion (block_measurable s n) d e
  rw [all,setIntegral_univ] at r
  rw [all,integrableOn_univ] at e
  exact ⟨e,r.unique a⟩

end PD3
