module

public import PD3.KeptBudget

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

namespace Window
variable {D} (C : Chart 3 N G) (v : D.Window G l h K low)
  (a : proper N B J j R r q)
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d)

include v a b

theorem dropped_whole (w : I → Bool) (p : 0 < (joint D.p).mass w) :
    dropped D.C₀.wiring D.p D.P (D.openCloud C B J R r q l)
      (GateCharge.spatial D.C₀ f) w ≤
      (6 * (K * vol X)^2) * ind (¬intact h (D.openCloud C B J R r q l) w) := by
  by_cases m : intact h (D.openCloud C B J R r q l) w
  · obtain ⟨_,e⟩ := m.1.layout a
    have c := (v.wired p).zero_lost e (f := f) b m.2
    rw [dropped_accept _ _ _ _ _ _ p m.1,ind_false (not_not.mpr m),mul_zero]
    change 5 * lost (D.wired w).C₀.wiring (D.wired w).p (D.wired w).P _
      (GateCharge.spatial (D.wired w).C₀ f) (D.wired w).w ^ 2 ≤ 0
    rw [c]
    norm_num
  rw [ind_true m,mul_one]
  have eq : (D.wired w).test f (fun _ => 1) = GateCharge.spatial D.C₀ f :=
    congrArg (GateCharge.spatial D.C₀)
      (show (D.wired w).weightedField f (fun _ => 1) = f by funext i; simp [weightedField])
  rw [← eq]
  exact (v.wired p).dropped_cap b.1 _ (by simp) _

theorem dropped_tent (w : I → Bool) (p : 0 < (joint D.p).mass w)
    (e : 0 < T) (k : r ≤ T) (x : X) :
    dropped D.C₀.wiring D.p D.P (D.openCloud C B J R r q l)
      (D.test f (Tent.weight G T x)) w ≤
    5 * (729*K*(2*(r:ℝ)+1))^2 +
      (6 * (K * vol X)^2) * ind (¬intact h (D.openCloud C B J R r q l) w) := by
  by_cases m : intact h (D.openCloud C B J R r q l) w
  · obtain ⟨_,z⟩ := m.1.layout a
    have c := (v.wired p).small_loss z (f := f) b m.2 e k x
    rw [dropped_accept _ _ _ _ _ _ p m.1,ind_false (not_not.mpr m),mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lost_nonneg ..) c _) (by norm_num)
  rw [ind_true m,mul_one]
  exact ((v.wired p).dropped_cap b.1 _ (tent_unit G e x) _).trans
    (le_add_of_nonneg_left (by positivity))

end Window
end Probe
end Gap

end PD3
