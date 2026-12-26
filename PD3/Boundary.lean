module

public import PD3.PhysicalExchange
public import PD3.PairBalance

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid Toth34.Slots Gap Gap.Canopy Two
namespace Pulse

set_option synthInstance.maxSize 512
variable {B J j j₀ R k g r n : ℕ} {s d t low : ℝ} {P : Profile B}
open Splice
open Two (avg charge)
variable {X : Type} [Fintype X] [DecidableEq X] {μ : Law (Equiv.Perm X)}
  {ε : ℝ} {x y : X}

def buffer (π : X → X) (r : ℕ) (x y : X) :=
  Ready π r x y ∧ ¬ Ready π (2*r) x y

theorem Exchange.roots (h : Exchange μ r ε) (x y : X) :
    |μ.E (fun π => charge π r x y)| ≤ μ.prob (fun π => buffer π r x y) + ε := by
  refine h (fun π => Ready π r x y) x y (fun _ => id) _ (fun _ => charge_bound ..)
    (fun _ e => by rw [Two.charge,ind_false e,zero_mul]) ?_ _ ?_
  · intro π τ i j hi hj p q e
    obtain ⟨d,u,v⟩ := (ready_iff ..).mp p
    have c : Cut π τ {x,y} x y i j := ⟨by simp,by simp,d,hi.le.trans u,hj.le.trans v,e⟩
    exact charge_neg c p q
  intro π u v τ i j hi hj e
  have a : Ready π (2*r) x y := by by_contra z; exact v ⟨u,z⟩
  exact (eligible a hi hj e).2.2

omit [Fintype X] [DecidableEq X] in
theorem boundary_site (π : X → X) (x y : X) (r : ℕ) :
    ind (buffer π r x y) ≤
      (ind (Long π x r ∧ Long π y r) - ind (Long π x (2*r) ∧ Long π y (2*r))) +
        (ind (Near π (2*r) x y)+ind (Near π (2*r) y x)) := by
  have k : ind (Long π x (2*r) ∧ Long π y (2*r)) ≤ ind (Long π x r ∧ Long π y r) :=
    ind_mono fun h => ⟨fun i u => h.1 i (by omega),fun i u => h.2 i (by omega)⟩
  have p := ind_or (Near π (2*r) x y) (Near π (2*r) y x)
  by_cases a : buffer π r x y
  · rw [ind_true a,ind_true (show Long π x r ∧ Long π y r from ⟨a.1.1,a.1.2.1⟩)]
    by_cases b : Long π x (2*r) ∧ Long π y (2*r)
    · have w : Near π (2*r) x y ∨ Near π (2*r) y x := by
        by_contra z
        exact a.2 ⟨b.1,b.2,not_or.mp z⟩
      rw [ind_true w] at p
      rw [ind_true b]
      linarith only [p]
    rw [ind_false b]
    linarith only [p,(ind_mem (Near π (2*r) x y ∨ Near π (2*r) y x)).1]
  rw [ind_false a]
  exact add_nonneg (sub_nonneg.mpr k) ((ind_mem _).1.trans p)

variable [Nonempty X]

def population (π : X → X) (r : ℕ) :=
  (uniform X).E fun x => ind (Long π x r)

omit [DecidableEq X] in
theorem boundary_avg (π : X → X) (r : ℕ) :
    avg (fun x y => ind (buffer π r x y)) ≤
      (population π r)^2 - (population π (2*r))^2 + 2*((↑(2*r:ℕ):ℝ)+1)/vol X := by
  refine (avg_le _ _ fun x y => boundary_site π x y r).trans ?_
  have b (m : ℕ) : avg (fun x y => ind (Long π x m ∧ Long π y m)) =
      (population π m)^2 := by simp only [population,Two.avg,ind_and,Law.const_mul,Law.mul_const,pow_two]
  rw [avg_add,avg_sub,b,b,avg_add,avg_flip (fun x y => ind (Near π (2*r) x y))]
  apply add_le_add le_rfl
  have k := rare π (id : X → X) injective_id (2*r)
  simp only [id] at k
  rw [mul_div_assoc]
  linarith

omit [DecidableEq X] in
theorem swap_avg {Y : Type} [Fintype Y] (ν : Law Y) (f : Y → X → X → ℝ) :
    (ν.E fun π => avg (f π)) = avg (fun x y => ν.E fun π => f π x y) := by
  rw [show (ν.E fun π => avg (f π)) =
      (ν.E fun π => ((uniform X).pair (uniform X)).E (fun z => f π z.1 z.2))
    by simp only [Law.pair_E,Two.avg],Law.swap,Law.pair_E]
  rfl

theorem Exchange.averaged (h : Exchange μ r ε) :
    |μ.E (fun π => avg (charge π r))| ≤ μ.E (fun π => (population π r)^2) -
      μ.E (fun π => (population π (2*r))^2) + 2*((↑(2*r:ℕ):ℝ)+1)/vol X + ε := by
  rw [swap_avg μ (fun π => charge π r)]
  refine (abs_le_avg h.roots).trans ?_
  rw [avg_add,show avg (fun _ _ : X => ε) = ε by simp [Two.avg]]
  simp only [Law.prob]
  rw [← swap_avg μ (fun π x y => ind (buffer π r x y))]
  exact add_le_add ((μ.mono fun π => boundary_avg π r).trans_eq
    (by rw [Law.add,Law.sub,Law.const])) le_rfl

end Pulse

end PD3
