module

public import PD3.HarmonicLocation
public import PD3.PortStopped

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Harmonic

open Toth34.Route Toth34.Grid Toth34.Slots Conduct MeshLift Current
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m R : ℕ} {o x y : Point 3 n}

variable {p d : ℝ} {D : Probe (Indices 3 n s m) (Point 3 n)}
  {h : Indices 3 n s m → Bool} {u : Point 3 n → Vertex n s m → ℝ}

theorem still (q : Thin D h p) (i : Indices 3 n s m) (x : Point 3 n)
    (e : ¬((D.C.edge i).Touch x ∧ h i = true))
    (a : Indices 3 n s m → Bool) (ha : 0 < (joint D.p).mass a) :
    D.bare.perm a (i,x) = (D.C₀.next i,x) := by
  change D.C₀.perm (blend D.locked D.w a) (i,x) = _
  by_cases z : (D.C.edge i).Touch x
  · have j : h i ≠ true := fun r => e ⟨z,r⟩
    have l : a i ≠ true := fun r => j (q.enabled ha r)
    have b : D.w i ≠ true := fun r => j (q.enabled q.active r)
    simp [Circuit.action,blend,Bool.eq_false_iff.mpr l,Bool.eq_false_iff.mpr b]
  exact D.C₀.fixed _ _ _ z

theorem still_trial (q : Thin D h p) (g : ∀ y, Caloric D.bare D.p (around R y) (u y))
    (d : ℝ) (i : Fin 3) : D.Idle h (totalTrial R d (around R) u i) := by
  refine ⟨D.i₀,fun a x _ _ e => sub_eq_zero.mpr ?_⟩
  rw [← D.bare_self,still q a x e _ q.active]
  apply sum_congr rfl
  intro y _
  change spur R d (location R y x) (u y (D.C₀.next a,x)) i =
    spur R d (location R y x) (u y (a,x)) i
  rcases le_or_gt (rise (location R y x)) 0 with b|b
  · rw [spur_zero b,spur_zero b]
  have h := (joint D.p).congr_on fun v s => congrArg (u y) (still q a x e v s)
  rw [Law.const] at h
  rw [← h]
  exact congrArg (fun t => spur R d (location R y x) t i) (g y (a,x) b)

theorem stopped_trial (e : ∀ y, ∀ z ∈ D.cut, 0 < rise (around R y z) → u y z = 0)
    (hr : 0 < R) (hd : 0 ≤ d) (i : Fin 3) :
    ∀ z ∈ D.cut, totalTrial R d (around R) u i z = 0 := by
  intro z hz
  refine sum_eq_zero fun y _ => ?_
  unfold trial
  rcases le_or_gt (rise (around R y z)) 0 with t|t
  · exact spur_zero t ..
  rw [e y z hz t,spur,cap,huber,huber,
    clip_eq (show |(0:ℝ)| ≤ d*(R:ℝ) by rw [abs_zero]; positivity),
    clip_eq (show |(0:ℝ)| ≤ (R:ℝ) by rw [abs_zero]; positivity)]
  ring

theorem bare_fits (a : D.C = table n s m) (p : 0 < R) (b : 2*(R+2) < side n)
    (o : Point 3 n) :
    Fits D.bare D.p (around R o) (chargeAt n s m) moving R := by
  intro v _ z
  have e : D.bare.perm v z =
      (table n s m).circuit.perm (blend D.locked D.w v) z := by
    change D.C.circuit.perm _ _ = _
    rw [a]
  rw [e]
  exact jump_shift p b _ _ _

theorem force_refresh (a : D.C = table n s m) (v : Vertex n s m → ℝ)
    (k : ∀ z ∈ D.cut, v z = 0) (i : Fin 3) :
    force D.bare D.p (chargeAt n s m i) v = refreshed D (MeshLift.direction i) v := by
  apply sum_congr rfl
  intro z _
  by_cases e : z ∈ D.unmarked
  · rw [k z (mem_union_right _ e),mul_zero,mul_zero]
  apply congrArg (· * v z)
  refine (joint D.p).congr fun b => ?_
  unfold row Probe.bias mask
  rw [ite_eq_right e,chargeAt,← a]

theorem board_interior (a : D.C = table n s m) (vr : 0 < R) (b : 2*(R+2) < side n)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) (q : Thin D h p)
    (g : ∀ y, Caloric D.bare D.p (around R y) (u y))
    (e : ∀ y, ∀ z ∈ D.cut, 0 < rise (around R y z) → u y z = 0)
    (M : Fin 3 → ℝ) (hm : ∀ i, 0 ≤ M i)
    (cost : ∀ (i : Fin 3) (v : Vertex n s m → ℝ),
      (∀ z ∈ D.cut, v z = 0) → D.Idle h v →
      refreshed D (MeshLift.direction i) v ^ 2 ≤ M i * D.bareWork v) :
    (∑ y, loss D.bare D.p R d (around R y) (u y)) ≤
      d * (500*((2*(R:ℝ)+1)^3) * (∑ i, M i) +
        2501 * (∑ y, expense D.bare D.p moving (around R y) (u y))) := by
  refine interior (by exact_mod_cast vr : (1:ℝ) ≤ R) hd hd₁ (bare_fits a vr b)
    g (by positivity) (location_overlap _ vr n) M hm ?_
  intro i
  have k := stopped_trial e vr hd i
  rw [force_refresh a _ k]
  exact cost i _ k (still_trial q g d i)

end Gap.Harmonic

end PD3
