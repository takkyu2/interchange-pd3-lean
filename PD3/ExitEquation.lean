module

public import PD3.Exposure
public import Toth34.Gate

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool)

theorem reverse_gap {π τ : Equiv.Perm S} {x y : S} (h : Flip π τ x y)
    (P : Finset S) (b : Option S → ℝ) (z : S) :
    gap P ∅ b π (π z) (τ z) + gap P ∅ b τ (τ z) (π z) = 0 := by
  have e (u v : S) (f : Flip π τ u v) :
      gap P ∅ b π (π u) (τ u) + gap P ∅ b τ (τ u) (π u) = 0 := by
    rw [f.left, ← f.gap_eq P ∅ b (notMem_empty _) (notMem_empty _)]
    unfold gap
    ring
  by_cases a : z = x
  · exact a.symm ▸ e x y h
  by_cases d : z = y
  · exact d.symm ▸ e y x h.comm
  simp [h.rest z a d,gap]

theorem gap_mean (P : Finset S) (b : Option S → ℝ) (z : S) :
    (joint p).E (fun w => (joint p).E (fun v =>
      gap P ∅ b (c.perm w) (c.perm w z) (c.perm v z))) = 0 := by
  let D := fun w v => gap P ∅ b (c.perm w) (c.perm w z) (c.perm v z)
  have h (i) : (joint p).E (fun w => (p i).E (fun t => D w (update w i t))) = 0 := by
    refine swap_zero p i D fun w t => ?_
    rcases single_update c w i t with u|⟨x,y,_,u⟩
    · simp [D,u,gap]
    exact reverse_gap u P b z
  have e (w) : (∑ i, (p i).E (fun t => D w (update w i t))) = (joint p).E (D w) := by
    apply one_query p (c.query z) (D w) w (by simp [D,gap])
    intro i a v t
    exact congrArg (gap P ∅ b (c.perm w) (c.perm w z)) (c.local_change v i t z a)
  change (joint p).E (fun w => (joint p).E (D w)) = 0
  simp_rw [← e]
  rw [Law.sum _ _ (fun i w => (p i).E (fun t => D w (update w i t)))]
  exact sum_eq_zero fun i _ => h i

def marked (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (f : Equiv.Perm S → ℝ) :=
  (joint p).E fun w => ind (Clear (c.perm w) P) * f (c.perm w)

def colour (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (b : Option S → ℝ) (z : S) :=
  marked c p P (fun π => b (arrival π P z)) / clearProb c p P

theorem exit_equation (P : Finset S) (b : Option S → ℝ) (z : S) :
    marked c p P (fun π => b (Route.exit π P z)) =
      transition c p (fun u => marked c p P (fun π => b (arrival π P u))) z := by
  have h := gap_mean c p P b z
  simp only [gap,← clear_iff,arrival_next,mul_sub,Law.sub,Law.const] at h
  rw [sub_eq_zero] at h
  rw [marked,← h]
  exact (joint p).swap _ (fun w v => ind (Clear (c.perm w) P) *
    b (arrival (c.perm w) P (c.perm v z)))

theorem exit_colour (P : Finset S) (b : Option S → ℝ) (z : S) :
    marked c p P (fun π => b (Route.exit π P z)) / clearProb c p P =
      transition c p (colour c p P b) z := by
  rw [exit_equation]
  simp only [transition,colour,div_eq_mul_inv,Law.mul_const]

variable {c p} {P : Finset S} {z : S}

theorem colour_pin (h : Grounded c p P) (b : Option S → ℝ) (a : z ∈ P) :
    colour c p P b z = b (some z) := by
  rw [colour,div_eq_iff h.prob_pos.ne',mul_comm]
  simp only [marked,arrival,a,↓reduceIte,Law.mul_const]
  rfl

theorem colour_free (b : Option S → ℝ) (a : z ∉ P) :
    colour c p P b z = transition c p (colour c p P b) z := by
  rw [← exit_colour]
  simp only [colour,arrival,a,↓reduceIte]

def hit (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (y : S) :=
  colour c p P (fun v => ind (v = some y))

theorem hit_pin (h : Grounded c p P) (y : S) (a : z ∈ P) :
    hit c p P y z = ind (z = y) := by
  simp [hit,colour_pin h _ a]

theorem hit_free (c : Wiring S G) (p : G → Law Bool) (y : S) (a : z ∉ P) :
    hit c p P y z = transition c p (hit c p P y) z :=
  colour_free _ a

theorem hit_mem (h : Grounded c p P) (y z : S) :
    0 ≤ hit c p P y z ∧ hit c p P y z ≤ 1 := by
  refine ⟨div_nonneg ((joint p).nonneg_E fun _ => mul_nonneg (ind_mem _).1
    (ind_mem _).1) h.prob_pos.le, (div_le_iff₀ h.prob_pos).mpr ?_⟩
  rw [one_mul]
  exact (joint p).mono fun _ => mul_le_of_le_one_right (ind_mem _).1 (ind_mem _).2

end Current

end PD3
