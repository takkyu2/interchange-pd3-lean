module

public import PD3.TraceBudget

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


variable {C : Chart 3 N G} {q : ℝ} {s : X → X} {f : I → ℝ}
  {T t τ d : ℕ} {good : (I → Bool) → Prop}

open Layout
variable {w u : I → Bool}

/-- Re-evaluate the same physical circuit with the specified gates. -/
abbrev wired (w : I → Bool) : Probe I X := {D with w := w}

def openCloud (C : Chart 3 N G) (B J R r : ℕ) (q : ℝ) (l : List I) (w : I → Bool) :=
  Frequent G r r (blocked C B J R ((D.wired w).cloud G R q l))

def intact (h : I → Bool) (good : (I → Bool) → Prop) (w : I → Bool) :=
  good w ∧ ∀ i, h i = true → good (update w i true)

def proper (N B J j R r : ℕ) (q : ℝ) :=
  RangeOK B N J ∧ Ample B ∧ j ≤ J ∧ 16 ≤ R ∧ R ≤ r ∧ 2*(2*r)+R ≤ B^j ∧ 0 ≤ q

def largeMode (f : I → ℝ) (w : I → Bool) := (∑ x, (D.wired w).current f x)^2

def totalModes (G : Ground X) (f : I → ℝ) (τ : ℕ) (w : I → Bool) :=
  Tent.modes G ((D.wired w).current f) τ

def bandMode (G : Ground X) (f : I → ℝ) (T : ℕ) (w : I → Bool) :=
  Tent.band G ((D.wired w).current f) T

theorem largeMode_nonneg (f : I → ℝ) (w : I → Bool) : 0 ≤ D.largeMode f w := sq_nonneg _

theorem totalModes_nonneg (G : Ground X) (f : I → ℝ) (τ : ℕ) (w : I → Bool) :
    0 ≤ D.totalModes G f τ w := Tent.modes_nonneg ..

theorem same_current (f : I → ℝ) (e : SameCell D.C₀.wiring D.P u w) :
    (D.wired u).current f = (D.wired w).current f := by
  funext y
  let g := fun x => ind (x = y)
  have z : (D.wired u).signed f g = (D.wired w).signed f g := e.flow (D.test f g)
  rw [← current_eq,← current_eq] at z
  simpa [g,ind] using z

theorem same_modes (G : Ground X) (f : I → ℝ) (τ : ℕ) (e : SameCell D.C₀.wiring D.P u w) :
    D.largeMode f u = D.largeMode f w ∧ D.totalModes G f τ u = D.totalModes G f τ w := by
  simp only [largeMode,totalModes,D.same_current f e,and_self]

variable {D}

omit [DecidableEq X] [Fintype X] in
theorem Window.wired (v : D.Window G l h K low) (p : 0 < (joint D.p).mass w) :
    (D.wired w).Window G l h K low :=
  ⟨p,v.rates,v.positive,v.half,v.bound,v.complete,v.order,v.edges⟩

theorem openCloud.layout (a : proper N B J j R r q)
    (k : D.openCloud C B J R r q l w) :
    ∃ s, (D.wired w).Layout C B J j R r q l s := by
  obtain ⟨g,u,b,c,d,e,t⟩ := a
  exact (D.wired w).layout_exists C g u b c d e t k

end Probe
end Gap

end PD3
