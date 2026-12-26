module

public import PD3.CycleSpan

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


open Alarm
variable (C : Chart 3 N G) {q : ℝ} {s : X → X}

variable {D C} {Y : Finset (I × X)} {i : I} {good : (I → Bool) → Prop}

omit [Fintype X] [DecidableEq X] in
theorem Window.on_mass (v : D.Window G l h K low) (b : h i = true) :
    0 < (joint D.p).mass (update D.w i true) := by
  have e : 0 < (D.p i).mass true := by
    rw [v.rates]
    exact v.positive.trans_le (Flags.both v.positive v.half b true)
  have d := mul_pos v.active e
  rw [joint_balance] at d
  exact pos_of_mul_pos_left d ((D.p i).nonneg _)

theorem Window.can_return (v : D.Window G l h K low)
    (a : D.Layout C B J j R r q l s)
    (stable : ∀ i, h i = true → good (update D.w i true))
    (t : Y ∈ internal D.truePerm D.P)
    {z w : I × X} (u : z ∈ Y) (k : w ∈ Y) (b : 2*r < G.dist z.2 w.2) :
    Accept D.C₀.wiring D.p D.P good (D.unmarked \ Y) D.w := by
  obtain ⟨i,d,j,e⟩ := v.large_contact a (internal_iff.mp t).2 u k b
  have p := v.on_mass d
  have m : update D.w i false = D.w := by rw [← j,update_eq_self]
  rcases e with ⟨m₁,m₂⟩|⟨m₁,m₂⟩
  · have f := (D.C₀.switch i).flip D.w
    rw [m] at f
    exact return_cycle (c := D.C₀.wiring) f t m₁ m₂ p (stable i d)
  have f := (D.C₀.switch i).comm.flip D.w
  rw [m] at f
  exact return_cycle (c := D.C₀.wiring) f t m₁ m₂ p (stable i d)

/-- Any omitted internal cycle is entirely local in space. -/
theorem Window.omitted_local (v : D.Window G l h K low)
    (a : D.Layout C B J j R r q l s)
    (stable : ∀ i, h i = true → good (update D.w i true))
    (t : Y ∈ internal D.truePerm D.P)
    (n : ¬Accept D.C₀.wiring D.p D.P good (D.unmarked \ Y) D.w)
    {z w : I × X} (u : z ∈ Y) (k : w ∈ Y) : G.dist z.2 w.2 ≤ 2*r :=
  le_of_not_gt (fun b => n (v.can_return a stable t u k b))

end Probe
end Gap

end PD3
