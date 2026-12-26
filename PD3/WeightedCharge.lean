module

public import PD3.PhysicalBias

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Two Splice Pulse
namespace MarkedCurrent

variable {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]
  {μ : Law (Equiv.Perm X)} {r : ℕ} {ε : ℝ} {x y : X}

def incoming (f : X → X → ℝ) (π : Equiv.Perm X) (x : X) := f (π.symm x) x

def signal (f : X → X → ℝ) (r : ℕ) (π : Equiv.Perm X) (x y : X) :=
  charge π r x y * (incoming f π x * incoming f π y)

omit [Nonempty X] [Fintype X] [DecidableEq X] in
theorem incoming_safe {π τ : Equiv.Perm X} {i j : ℕ}
    (p : Ready π r x y) (hi : i < r) (hj : j < r)
    (e : Flip π τ (π^[i] x) (π^[j] y)) :
    τ.symm x = π.symm x := by
  have s : π.symm x ≠ π^[i] x := by
    intro h
    exact p.1 i hi (by rw [iterate_succ_apply',← h,Equiv.apply_symm_apply])
  have t : π.symm x ≠ π^[j] y := by
    intro h
    exact p.2.2.2 ⟨j+1,hj,by rw [iterate_succ_apply',← h,Equiv.apply_symm_apply]⟩
  exact τ.injective (by rw [e.rest _ s t,Equiv.apply_symm_apply,Equiv.apply_symm_apply])

omit [Nonempty X] in
theorem signal_price (h : Exchange μ r ε) (f : X → X → ℝ) (b : ∀ i j, |f i j| ≤ 1)
    (x y : X) :
    |μ.E (fun π => signal f r π x y)| ≤ μ.prob (fun π => buffer π r x y) + ε := by
  refine h (fun π => Ready π r x y) x y (fun _ => id) _ ?_
    (fun π e => by rw [signal,Two.charge,ind_false e,zero_mul,zero_mul]) ?_ _ ?_
  · intro π
    rw [signal,abs_mul,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (charge_bound ..)
    exact (mul_le_of_le_one_right (abs_nonneg _) (b ..)).trans (b ..)
  · intro π τ i j hi hj p q e
    obtain ⟨d,u,v⟩ := (ready_iff ..).mp p
    have c : Cut π τ {x,y} x y i j := ⟨by simp,by simp,d,hi.le.trans u,hj.le.trans v,e⟩
    have p' : Ready π r y x := ⟨p.2.1,p.1,p.2.2.2,p.2.2.1⟩
    simp only [signal,incoming,charge_neg c p q,incoming_safe p hi hj e,
      incoming_safe p' hj hi e.comm,neg_mul]
  intro π u v τ i j hi hj e
  have a : Ready π (2*r) x y := by by_contra z; exact v ⟨u,z⟩
  exact (eligible a hi hj e).2.2

theorem signal_mean (h : Exchange μ r ε) (f : X → X → ℝ) (b : ∀ i j, |f i j| ≤ 1) :
    |μ.E (fun π => avg (signal f r π))| ≤
      μ.E (fun π => population π r ^ 2 - population π (2*r) ^ 2) +
        2*((↑(2*r:ℕ):ℝ)+1)/vol X + ε := by
  rw [swap_avg μ (signal f r)]
  refine (abs_le_avg (signal_price h f b)).trans ?_
  rw [avg_add,show avg (fun _ _ : X => ε) = ε by simp [Two.avg]]
  simp only [Law.prob]
  rw [← swap_avg μ (fun π x y => ind (buffer π r x y))]
  exact add_le_add ((μ.mono fun π => boundary_avg π r).trans_eq
    (by rw [Law.add,Law.const])) le_rfl

def quadratic (π : Equiv.Perm X) (g : X → ℝ) :=
  avg fun x y => ind (Same π x y) * (g x * g y)

def net (π : Equiv.Perm X) (g : X → ℝ) (r : ℕ) :=
  (uniform X).E fun x => ind (Long π x r) * g x

omit [DecidableEq X] in
theorem weighted_compare (π : Equiv.Perm X) (g : X → ℝ) (b : ∀ x, |g x| ≤ 1) (r : ℕ) :
    |2*quadratic π g - net π g r ^ 2 -
       avg (fun x y => charge π r x y * (g x * g y))| ≤ 4*((r:ℝ)+1)/vol X := by
  have h (x y : X) :
      |2*(ind (Same π x y)*(g x*g y)) - (ind (Long π x r)*g x)*(ind (Long π y r)*g y) -
        charge π r x y * (g x*g y)| ≤
      2*(ind (Near π r x y)+ind (Near π r y x)) := by
    have e := price π.injective r x y
    rw [ind_and] at e
    have p : |g x * g y| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (b y)).trans (b x)
    rw [show 2*(ind (Same π x y)*(g x*g y)) -
        (ind (Long π x r)*g x)*(ind (Long π y r)*g y) - charge π r x y * (g x*g y) =
        (2*ind (Same π x y) - ind (Long π x r)*ind (Long π y r) - charge π r x y) *
          (g x*g y) by ring,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) p).trans e
  have a := abs_le_avg h
  rw [avg_sub,avg_sub,avg_mul,avg_mul,avg_add,
    avg_flip (fun x y => ind (Near π r x y))] at a
  have c : avg (fun x y => (ind (Long π x r)*g x)*(ind (Long π y r)*g y)) =
      net π g r ^ 2 := by simp only [net,avg,Law.const_mul,Law.mul_const,pow_two]
  rw [c] at a
  refine a.trans ?_
  have y := rare π (id : X → X) injective_id r
  simp only [id] at y
  rw [mul_div_assoc]
  linarith only [y]

omit [Fintype X] [Nonempty X] [DecidableEq X] in
theorem carry (π : Equiv.Perm X) (x y : X) (r : ℕ) :
    (Same π (π x) (π y) ↔ Same π x y) ∧ (Long π (π x) r ↔ Long π x r) := by
  simp only [Same,Long,iterate_succ_apply',← iterate_succ_apply,ne_eq,π.injective.eq_iff,and_self]

omit [DecidableEq X] in
theorem previous (π : Equiv.Perm X) (f : X → X → ℝ) (r : ℕ) :
    quadratic π (incoming f π) = quadratic π (fun x => f x (π x)) ∧
    net π (incoming f π) r = net π (fun x => f x (π x)) r := by
  simp only [quadratic,net,avg,uniform_E]
  constructor
  · congr 1
    refine (Equiv.sum_comp π _).symm.trans (sum_congr rfl (fun x _ => ?_))
    congr 1
    refine (Equiv.sum_comp π _).symm.trans (sum_congr rfl (fun y _ => ?_))
    simp only [(carry π x y r).1,incoming,Equiv.symm_apply_apply]
  congr 1
  refine (Equiv.sum_comp π _).symm.trans (sum_congr rfl (fun x _ => ?_))
  simp only [(carry π x x r).2,incoming,Equiv.symm_apply_apply]

def residual (f : X → X → ℝ) (r : ℕ) (π : Equiv.Perm X) :=
  2*quadratic π (fun x => f x (π x)) - (net π (fun x => f x (π x)) r)^2 -
    (population π r ^ 2 - population π (2*r) ^ 2)

/-- A single exchange controls a quadratic expression in all cycle sums.
Incoming data are preserved exactly, including when a cut is at offset 0. -/
theorem exchange_residual (h : Exchange μ r ε) (f : X → X → ℝ) (b : ∀ i j, |f i j| ≤ 1) :
    μ.E (residual f r) ≤ 8*((r:ℝ)+1)/vol X + ε := by
  have e (π : Equiv.Perm X) := weighted_compare π (incoming f π) (fun _ => b ..) r
  have a := (abs_le.mp (signal_mean h f b)).2
  have p (π : Equiv.Perm X) : residual f r π ≤ avg (signal f r π) -
      (population π r ^ 2 - population π (2*r) ^ 2) + 4*((r:ℝ)+1)/vol X := by
    have w := (abs_le.mp (e π)).2
    rw [(previous π f r).1,(previous π f r).2] at w
    unfold residual signal
    linarith only [w]
  refine (μ.mono p).trans ?_
  rw [Law.add,Law.sub,Law.const]
  have d : 2*((↑(2*r:ℕ):ℝ)+1)/vol X ≤ 4*((r:ℝ)+1)/vol X := by
    apply div_le_div_of_nonneg_right _ (vol_pos X).le
    push_cast
    linarith
  rw [show 8*((r:ℝ)+1)/vol X = 2 * (4*((r:ℝ)+1)/vol X) by ring]
  linarith only [d,a]

end MarkedCurrent

end PD3
