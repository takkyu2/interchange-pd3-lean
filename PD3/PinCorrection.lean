module

public import PD3.PinStationary

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
variable {s p : ℝ}

theorem last_term (s p : ℝ) (n t j : ℕ) (ω : Ω) {x : Loc} (hx : x ∈ sites 3 n) :
    p*(1-p)^(j+1) * (siteTerm s n (max t j) (j+1) x ω -
      siteTerm s n (max t (j+1)) (j+1) x ω) =
    if life s n x ω = j+1 then rootCorr s p n t x ω else 0 := by
  simp only [rootCorr,siteTerm,duration s n ω hx,max_lt_iff]
  by_cases a : life s n x ω = j+1
  · simp [a]
  rw [ite_eq_right a]
  split_ifs <;> first | omega | ring

theorem correction (s p : ℝ) (n t : ℕ) :
    corr s p n t = fun ω => ∑ j ∈ range (volumeN n),
      p*(1-p)^(j+1) * (spaceAvg s n (max t j) (j+1) ω -
        spaceAvg s n (max t (j+1)) (j+1) ω) := by
  funext ω
  have a (x) (hx : x ∈ sites 3 n) : rootCorr s p n t x ω =
      ∑ j ∈ range (volumeN n), p*(1-p)^(j+1) * (siteTerm s n (max t j) (j+1) x ω -
        siteTerm s n (max t (j+1)) (j+1) x ω) := by
    simp only [last_term s p n t _ ω hx]
    have lo : 0 < life s n x ω := card_pos.mpr ⟨_,self_mem _ hx⟩
    have hi : life s n x ω ≤ volumeN n :=
      (card_le_card (filter_subset ..)).trans_eq (size_eq _)
    rw [sum_eq_single (life s n x ω - 1)]
    · rw [ite_eq_left (by omega)]
    · intro j _ e; exact ite_eq_right (by omega)
    · simp only [mem_range]; omega
  rw [← root_sum,sum_congr rfl a,sum_comm,sum_div]
  simp only [spaceAvg,← mul_sum,sum_sub_distrib,mul_div_assoc,sub_div]

theorem corr_int (hs : 0 < s) (p : ℝ) (n t : ℕ) :
    Integrable (corr s p n t) (law 3 s) := by
  rw [correction]
  exact integrable_finsetSum _ (fun j _ =>
    ((avg_int hs n (max t j) (j+1)).sub (avg_int hs n (max t (j+1)) (j+1))).const_mul _)

theorem corr_formula (hs : 0 < s) (p : ℝ) (n t : ℕ) :
    (∫ ω, corr s p n t ω ∂law 3 s) =
    ∑ j ∈ range (volumeN n), p*(1-p)^(j+1) *
      (before s n (max t j) (j+1) - before s n (max t (j+1)) (j+1)) := by
  have a (j) := avg_int hs n (max t j) (j+1)
  have b (j) := avg_int hs n (max t (j+1)) (j+1)
  have d (j) (_ : j ∈ range (volumeN n)) :
      Integrable (fun ω => p*(1-p)^(j+1) * (spaceAvg s n (max t j) (j+1) ω -
        spaceAvg s n (max t (j+1)) (j+1) ω)) (law 3 s) := ((a j).sub (b j)).const_mul _
  rw [correction]
  simp only [integral_finsetSum _ d]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,integral_sub (a j) (b j),avg_expect hs,avg_expect hs]

theorem cost_int (hs : 0 < s) (hp : p ∈ Set.Icc 0 1) (n t : ℕ) :
    Integrable (cost s p n t) (law 3 s) := by
  have b : cost s p n t = fun ω =>
      (∑ j ∈ range (volumeN n), p^2*(1-p)^j * spaceAvg s n (max t j) (j+1) ω) +
        corr s p n t ω := funext (finite_identity s hp n t)
  rw [b]
  exact (integrable_finsetSum (range (volumeN n)) (fun j _ =>
    (avg_int hs n (max t j) (j+1)).const_mul (p^2*(1-p)^j))).add (corr_int hs p n t)

theorem quad_int (hs : 0 < s) (n t : ℕ) (B : Finset Loc) :
    Integrable (fun ω => quad s n t ω B) (law 3 s) := by
  apply Integrable.div_const
  apply integrable_finsetSum
  intro x hx
  apply integrable_finsetSum
  intro j _
  have m : MeasurableSet {ω | arc (box s n ω) x j B} := by
    have a : Measurable (fun ω => ind (arc (box s n ω) x j B)) :=
      measurable_obs s n fun _ f _ => ind (arc f x j B)
    have e : {ω | arc (box s n ω) x j B} = {ω | ind (arc (box s n ω) x j B) = 1} := by
      ext; simp [ind]
    rw [e]
    exact measurableSet_eq_fun a measurable_const
  convert (site_int hs n t (j+1) hx).indicator m using 1
  funext ω
  simp [ind,Set.indicator,ite_mul]

def mean (s p : ℝ) (n t : ℕ) := ∫ ω, cost s p n t ω ∂law 3 s

/-- Exact pin-arc mean decomposition allowing a lower length cutoff t. With t = 0
the first moment in the sum is the expected squared displacement over j + 1 periods. -/
theorem equation_four (hs : 0 < s) (hp : p ∈ Set.Icc 0 1) (n t : ℕ) :
    mean s p n t =
      (∑ j ∈ range (volumeN n), p^2*(1-p)^j * before s n (max t j) (j+1)) +
        ∫ ω, corr s p n t ω ∂law 3 s := by
  have a (j) (_ : j ∈ range (volumeN n)) :=
    (avg_int hs n (max t j) (j+1)).const_mul (p^2*(1-p)^j)
  have b : cost s p n t = fun ω =>
      (∑ j ∈ range (volumeN n), p^2*(1-p)^j * spaceAvg s n (max t j) (j+1) ω) +
        corr s p n t ω := funext (finite_identity s hp n t)
  rw [mean,b,integral_add (integrable_finsetSum _ a) (corr_int hs p n t),integral_finsetSum _ a]
  simp only [integral_const_mul,avg_expect hs]

end Pin

end PD3
