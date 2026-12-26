module

public import PD3.ArcRectangle
public import PD3.PhysicalExchange

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Splice Two
namespace TraceArc
variable {X : Type} [Fintype X] [DecidableEq X]
  {π τ : Equiv.Perm X} {f : X → X → ℝ} {x y : X} {i j t k r h : ℕ}

open Pulse
variable {μ : Law (Equiv.Perm X)} {ε : ℝ}

theorem compare (e : Exchange μ r ε) (p : ∀ x y, |f x y| ≤ 1) (w : 2*r < h) (x y : X) :
    μ.prob (Source f x y r h) ≤ 2 * μ.prob (fun π => LargeCycle π f (3*h)) + ε := by
  let A := Source f x y r h
  let B := Sink f x y r h
  let T := fun π => A π ∨ B π
  have a (π : Equiv.Perm X) (v : T π) : Ready π r x y := by
    rcases v with z|z
    · obtain ⟨d,l,m⟩ := (ready_iff ..).mp z.1
      exact (ready_iff ..).mpr ⟨d,by omega,by omega⟩
    exact z.1
  have b (π) (v : T π) :
      ind (A π) - ind (B π) = charge π r x y := by
    rw [charge,ind_true (a π v)]
    rcases v with z|z
    · rw [ind_true z,ind_false (show ¬ B π from fun r => r.2.1 z.2.1),ind_true z.2.1]
      ring
    rw [ind_false (show ¬ A π from fun r => z.2.1 r.2.1),ind_true z,ind_false z.2.1]
    ring
  have c : |μ.E (fun π => ind (A π) - ind (B π))| ≤ μ.prob B + ε := by
    refine e T x y a _ ?_ ?_ ?_ B ?_
    · intro π
      rw [abs_le]
      constructor <;> linarith [ind_mem (A π),ind_mem (B π)]
    · intro π v
      simp [ind_false (not_or.mp v).1,ind_false (not_or.mp v).2]
    · intro π τ i j u v g k z
      rw [b _ g,b _ k]
      obtain ⟨d,l,m⟩ := (ready_iff ..).mp (a π g)
      exact charge_neg ⟨by simp,by simp,d,u.le.trans l,v.le.trans m,z⟩ (a π g) (a τ k)
    intro π z m τ i j u v l
    exact Or.inr (sent p (by omega) (Or.resolve_right z m) u v l)
  rw [Law.sub] at c
  have u : μ.prob B ≤ μ.prob (fun π => LargeCycle π f (3*h)) :=
    μ.prob_mono fun _ z => z.2.2
  change μ.prob A ≤ _
  change |μ.prob A - μ.prob B| ≤ _ at c
  linarith only [u,(abs_le.mp c).2]

variable [Nonempty X]

theorem big_price (e : Exchange μ r ε) (p : ∀ x y, |f x y| ≤ 1) (w : 2*r < h) :
    μ.prob (fun π => Big π f (8*h)) ≤
      (vol X / h)^2 * (2 * μ.prob (fun π => LargeCycle π f (3*h)) + ε) := by
  let A := fun (π : Equiv.Perm X) (z : X × X) => ind (Source f z.1 z.2 r h π)
  let ν := uniform (X × X)
  have q (π : Equiv.Perm X) :
      ind (Big π f (8*h))*((h:ℝ)/vol X)^2 ≤ ν.E (A π) := by
    by_cases c : Big π f (8*h)
    · have a := source_count p w c
      rw [ind_true c,one_mul,div_pow,show ν = uniform (X × X) from rfl,uniform_E]
      have b : vol (X × X) = (vol X)^2 := by simp [vol,pow_two]
      rw [b]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have l := sum_ind (univ.filter (fun z : X × X => Source f z.1 z.2 r h π))
      simp only [mem_filter,mem_univ,true_and] at l
      unfold A
      rw [l,pow_two]
      exact_mod_cast a
    rw [ind_false c,zero_mul]
    exact ν.nonneg_E fun _ => (ind_mem _).1
  have c := μ.mono q
  rw [Law.mul_const,Law.swap] at c
  have b := c.trans ((ν.mono (fun z => compare e p w z.1 z.2)).trans_eq (Law.const ..))
  have j : 0 < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  have x := vol_pos X
  rw [div_pow]
  rw [div_pow] at b
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (vol X^2)]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at b
  exact b

end TraceArc

end PD3
