module

public import PD3.ResolWire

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


open Current.Resol

variable {q δ ε β γ ρ : ℝ} {o u : Environment I}
  {f : I → ℝ} {T : ℕ} {x y : X}

def usable (G : Ground X) (l : List I) (K low : ℝ) (o : Environment I) :=
  (D.observed low o).Window G l o.1 K low

def shield (G : Ground X) (l : List I) (K low : ℝ) (F : Environment I → ℝ)
    (w : Environment I) :=
  if D.usable G l K low w then F w else 0

def leak (G : Ground X) (l : List I) (K low : ℝ) (H r : ℕ) (a : X) (w : Environment I) :=
  ¬ (D.usable G l K low w ∧ D.sheltered G a (2*H+2) r w.2)

def glowing (G : Ground X) (l : List I) (K low β : ℝ) (f : I → ℝ) (φ : X → ℝ) (a : X) :=
  D.shield G l K low (fun w => (D.observed low w).lamp w.1 β f φ a)

def atRate (G : Ground X) (l : List I) (K low : ℝ) (f : I → ℝ) (φ : X → ℝ) (β : ℝ) :=
  D.shield G l K low (fun w =>
    let E := D.observed low w
    traceWith E.bare E.p (E.test f φ) (E.res w.1 β))

def atSlope (G : Ground X) (l : List I) (K low : ℝ) (f : I → ℝ) (φ : X → ℝ) (β : ℝ) :=
  D.shield G l K low (fun w => (D.observed low w).slopeField w.1 β f φ)

omit [DecidableEq X] [Fintype X] in
theorem shield_bound {F : Environment I → ℝ} (o : Environment I) (n : 0 ≤ δ)
    (u : D.usable G l K low o → |F o| ≤ δ) :
    |D.shield G l K low F o| ≤ δ := by
  unfold shield
  split
  · exact u ‹_›
  rwa [abs_zero]

theorem slope_sum (G : Ground X) (l : List I) (K low β : ℝ) (f : I → ℝ) (φ : X → ℝ)
    (o : Environment I) :
    ∑ a, D.glowing G l K low β f φ a o = β * D.atSlope G l K low f φ β o := by
  by_cases c : D.usable G l K low o
  · simp only [glowing,atSlope,shield,ite_eq_left c]
    exact Window.lamp_total c _ _ _
  simp [glowing,atSlope,shield,c]

theorem atRate_deriv (G : Ground X) (l : List I) (K low : ℝ) (f : I → ℝ) (φ : X → ℝ)
    (o : Environment I) (p : 0 < β) :
    HasDerivAt (fun t => D.atRate G l K low f φ t o)
      (-(β⁻¹ * D.atSlope G l K low f φ β o)) β := by
  by_cases c : D.usable G l K low o
  · simp only [atRate,atSlope,shield,ite_eq_left c]
    exact deriv_slope ((D.observed low o).bare_grounded (Window.active c)) p _ _
  simp only [atRate,atSlope,shield,ite_eq_right c,mul_zero,neg_zero]
  exact hasDerivAt_const _ _

def lampPrice (K ρ : ℝ) (T : ℕ) := (1+K) * (37/(T:ℝ)^3 * (ρ⁻¹+1))
def nearPrice (V K ε : ℝ) := (1+K) * (4*((1+K)*V) * ε)
def farPrice (V K ε : ℝ) := (1+K) * ((1+K)*V * ε)

omit [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I] in
theorem tight.raise (p : 0 < ρ) (t : tight ρ ε H) (e : ρ ≤ β) :
    tight β ε H := ⟨t.1,t.2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) _) t.1)⟩


variable (C : Chart 3 N G) (n : 0 ≤ K) (d : 0 < T) (j₁ : T ≤ N)
    (b : ∀ i, |f i| ≤ 1) (a : D.Axial G N f)
    (p : 0 < ρ) (t : tight ρ ε H) (g : 2*H+2 ≤ r)

include C n d j₁ b a p t g
theorem lamp_control (l : List I) (low : ℝ) (x : X) (e : ρ ≤ β) :
    let F := D.glowing G l K low β f (Tent.weight G T x)
    let A := D.leak G l K low H r
    (∀ y w, |F y w| ≤ lampPrice K ρ T) ∧
    (∀ y w u, D.here G y (r+1) w u → ¬A y w → ¬A y u →
      |F y w - F y u| ≤ nearPrice (vol X) K ε) ∧
    ∀ y w, T+H < G.dist x y → |F y w| ≤ farPrice (vol X) K ε := by
  intro F A
  have m := p.trans_le e
  have s := t.raise p e
  have := t.1
  refine ⟨fun y w => D.shield_bound w (by unfold lampPrice; positivity) (fun j => ?_),
    fun y w u v j k => ?_,fun y w c => D.shield_bound w
      (by unfold farPrice vol; positivity) (fun j => ?_)⟩
  · apply (Window.lamp_bound j C m d b a j₁ x y).trans
    unfold lampPrice
    gcongr
  · obtain ⟨l₁,l₂⟩ := of_not_not j
    obtain ⟨q₁,q₂⟩ := of_not_not k
    simp only [F,glowing,shield,ite_eq_left l₁,ite_eq_left q₁]
    exact Window.lamp_same l₁ C m d b q₁ s rfl x y
      (v.agree_on (Window.edges l₁) (H := 2*H+1) g l₂ q₂ low)
  exact Window.lamp_far j C m d b s x y c


end Probe
end Gap

end PD3
