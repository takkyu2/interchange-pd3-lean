module

public import PD3.PoolCapacity
public import PD3.PortUniform
public import PD3.PinPolar
public import PD3.BandRoll

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Pool

open Toth34.Route Toth34.Grid Conduct Canopy Wind Slots MeshLift Current
set_option synthInstance.maxSize 512
variable {n m R : ℕ} {s ρ a b : ℝ} {l : List (Indices 3 n s m)} {o : draw n s m}

variable {A : Setup} {i : Fin 3}

open Marks VectorOrder CurrentBand ProbabilityTheory

theorem net_rotate (hs : 0 < s) (P : Finset (Point 3 n)) (d : Fin 3) :
    IdentDistrib (actualNet s 0 (P.image (Axis.site d n))) (actualNet s d P)
      (law 3 s) (law 3 s) := by
  let g := Axis.site d n
  let F (σ : State n) (u : Loc → Loc) :=
    netValue σ (P.image g) (fun z => (u z.val 0 : ℝ))
  have y := Axis.observation_iso hs n d F
  have l (σ : State n) (u : Loc → Loc) :
      F (Axis.perm d σ) (Axis.conjugate d u) =
        netValue σ P (fun z => (u z.val d:ℝ)) := by
    have h : Semiconj g σ (Axis.perm d σ) := fun _ => (Axis.perm_site ..).symm
    unfold F netValue
    rw [map_dead _ _ _ h,sum_image g.injective.injOn]
    refine congrArg (fun x : ℝ => x^2) (sum_congr rfl fun z _ => ?_)
    simp only [Axis.conjugate,comp_apply,g,Axis.site_coe,Axis.rot_twice]
    simp only [Axis.rot,Axis.first]
  simp only [l] at y
  exact y

theorem net_axes (hs : 0 < s) (ρ : ℝ) (n : ℕ) (d : Fin 3) :
    netMean s ρ n d = netMean s ρ n 0 := by
  let g := Axis.site d n
  have y : (chooseSet (Point 3 n) ρ).image (Finset.image g) = chooseSet _ ρ :=
    marks_image (fun _ => Law.coin ρ) (fun _ => Law.coin ρ) g g.injective (fun _ => rfl)
      fun z h => False.elim (h (g.surjective z))
  unfold netMean
  conv_rhs => rw [← y, Law.image_E]
  exact congrArg _ (funext fun P => (net_rotate hs P d).integral_eq.symm)

def netSmall (A : Setup) (s ρ : ℝ) (n m : ℕ) :=
  ∀ i : Fin 3, (lot n s ρ A.p m).E (netSquare i) * network A.B A.r s A.p n ≤
    4/logSide n * V n

theorem net_control :
    ∀ᶠ s : ℝ in atTop, ∀ A : Setup, 100000 ≤ A.B → 0 < A.p → A.p ≤ 1 →
      ∃ q : ℕ, ∀ᶠ n in atTop, ∀ ρ ∈ Set.Ioc (0:ℝ) 1, logSide n ^ q ≤ ρ * V n →
        ∀ᶠ m in atTop, netSmall A s ρ n m := by
  filter_upwards [net_payment,eventually_gt_atTop 0] with s g hs
  intro A B hp h₁
  let w := network A.B A.r s A.p
  obtain ⟨q,y⟩ := g _ (slow_log.mul (network_slow B A.r s A.p))
  refine ⟨q,?_⟩
  filter_upwards [y,logSide_top.eventually (eventually_gt_atTop 0)] with n z t
  intro ρ hρ e
  unfold netSmall
  apply eventually_all.mpr
  intro i
  refine ((net_convergence hs hp h₁ n ρ i).mul_const (w n)).eventually (ge_mem_nhds ?_)
  rw [net_axes hs,div_mul_eq_mul_div,lt_div_iff₀ t]
  have c : 0 ≤ netMean s ρ n 0 := Law.nonneg_E _ fun _ => integral_nonneg fun _ => sq_nonneg _
  have f := z ρ hρ e
  change |logSide n * w n| * _ ≤ 3 at f
  rw [← mul_div_assoc,div_le_iff₀ (V_pos n)] at f
  linarith only [(mul_le_mul_of_nonneg_right (le_abs_self _) c).trans f,V_pos n]

theorem missed_eq (ρ : ℝ) (A : Setup) (l : List (Indices 3 n s m)) :
    (lot n s ρ A.p m).prob (fun o => ¬usable A l o) =
    (lot n s ρ A.p m).prob (fun o => ¬stage A.B A.r A.p (ceilingW n) l o) := by
  unfold Law.prob Law.E
  apply sum_congr rfl
  intro o _
  rcases (Law.nonneg (lot n s ρ A.p m) o).eq_or_lt with e | e
  · rw [← e,zero_mul,zero_mul]
  simp only [usable,supported e,and_true]

def spending (A : Setup) (s a : ℝ) := |priceRate A.B A.r s A.p a| + 128

set_option maxHeartbeats 520000 in
theorem spend_bound (t : 1 ≤ logSide n) (y : Ready A l) (h : chance s m ≤ A.p)
    (z : bounded n s m A.p) (u : taxes A ρ l) (w : netSmall A s ρ n m)
    (f : (lot n s ρ A.p m).E (scenePrice A.B A.k 0 i (Conduct.obstacles A.p l)) ≤ a * V n) :
    (lot n s ρ A.p m).E (payoff A.B A.r A.k A.p (ceilingW n) l i) ≤
      V n * spending A s a := by
  obtain ⟨_,_,_,_,_,_,_,hs,hp,_,hq,_⟩ := y
  have j := V_pos n
  have c : 4/logSide n ≤ 4 := div_le_self (by norm_num) t
  refine (payoff_mean hs hq hp h z f u).trans ?_
  unfold spending
  linarith only [(w i).trans (mul_le_mul_of_nonneg_right c j.le),
    mul_le_mul_of_nonneg_left (le_abs_self (priceRate A.B A.r s A.p a)) j.le]

end Gap.Pool

end PD3
