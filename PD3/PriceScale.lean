module

public import PD3.TagConcentration

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Harmonic (Vertex around moving)

open CurrentBand Canopy Wind Marks
namespace Price
variable {q e h i : ℕ} {β ε δ : ℝ} {w : ℕ → ℝ}
set_option synthInstance.maxSize 1024

abbrev Slow (R : ℕ → ℕ) := Polylog (fun n => (R n:ℝ))
def Scale (w : ℕ → ℝ) := Polylog w ∧ ∀ᶠ n in atTop, 1 ≤ w n

variable {r t : ℕ → ℕ} {v : ℕ → ℝ}

theorem Slow.add (u : Slow r) (z : Slow t) : Slow (fun n => r n + t n) := by
  simpa only [Slow,Nat.cast_add] using Below.add u z

theorem Slow.mul (u : Slow r) (z : Slow t) : Slow (fun n => r n * t n) := by
  simpa only [Slow,Nat.cast_mul] using Below.mul u z

theorem constant (k : ℕ) : Slow (fun _ => k) := slow_const k

theorem Slow.count (u : Slow r) : Scale (fun n => Sync.count (r n)) := by
  unfold Sync.count
  constructor
  · exact Below.pow (Slow.add (Slow.mul (constant 2) u) (constant 1)) 3
  exact Eventually.of_forall fun _ => one_le_pow₀ (by exact_mod_cast Nat.succ_pos _)

theorem Scale.mul (u : Scale w) (z : Scale v) : Scale (fun n => w n * v n) :=
  ⟨u.1.mul z.1,(u.2.and z.2).mono fun _ h => one_le_mul_of_one_le_of_one_le h.1 h.2⟩

theorem Scale.feasible (u : Scale w) :
    ∀ᶠ n in atTop, ∀ ρ, Region 1 q n ρ → ρ * w n < 1 := by
  filter_upwards [u.1.lt_side] with n t
  intro ρ y
  have d := y.2.2
  rw [pow_one] at d
  exact (mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt t) y.1.1).trans_le d

theorem Scale.choose (u : Scale w) :
    ∃ R : ℕ → ℕ, Slow R ∧ Tendsto R atTop atTop ∧ ∀ᶠ n in atTop, w n ≤ R n := by
  obtain ⟨j,x⟩ := (logRank_large (u.1.add slow_log)).exists
  refine ⟨logRank j,logRank_slow j,?_,?_⟩
  · have y : Tendsto (fun n => (logRank j n:ℝ)) atTop atTop :=
      tendsto_atTop_mono' _ (show ∀ᶠ n in atTop, logSide n ≤ (logRank j n:ℝ) from
        (x.and u.2).mono fun n h => by linarith only [h.1,h.2]) logSide_top
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [y.eventually (eventually_ge_atTop (k:ℝ))] with n h using by exact_mod_cast h
  filter_upwards [x,logSide_top.eventually (eventually_ge_atTop 0)] with n h c
  linarith

theorem Scale.enlarge (u : Scale w) (z : Polylog v) {J : ℝ} (p : 1 ≤ J) :
    Scale (fun n => J * w n * (|v n| + 1)) := by
  refine ⟨((slow_const J).mul u.1).mul (z.abs.add (slow_const 1)),?_⟩
  filter_upwards [u.2] with n a
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le p a)
    (le_add_of_nonneg_left (abs_nonneg _))

theorem scale_const {a : ℝ} (u : 1 ≤ a) : Scale (fun _ => a) :=
  ⟨slow_const a,Eventually.of_forall fun _ => u⟩

theorem scale_abs (u : Polylog w) : Scale (fun n => |w n| + 1) :=
  ⟨u.abs.add (slow_const 1),Eventually.of_forall fun _ => le_add_of_nonneg_left (abs_nonneg _)⟩

theorem Scale.local_bound_at (u : Scale w) (hs : 0 < s) (hp : 0 < p) (z : p ≤ 1) :
    ∃ r : ℕ → ℕ, Slow r ∧ ∀ᶠ n in atTop, ∀ ρ, ∀ᶠ m in atTop,
      (rooted (lot n s ρ p m)).prob (fun x => ¬Local (r n) x) ≤ 1/w n := by
  obtain ⟨r,a,c,b⟩ := ((scale_const (by norm_num : (1:ℝ) ≤ 1024)).mul u).choose
  refine ⟨r,a,?_⟩
  filter_upwards [u.2,b,(tendsto_natCast_atTop_atTop.comp c).eventually
    (eventually_ge_atTop (512*s))] with n h g k
  change 512*s ≤ (r n:ℝ) at k
  intro ρ
  have t : 0 < (r n:ℝ)/512 := by linarith
  filter_upwards [local_bound (R := r n) n hs t (by linarith) (by linarith) hp z ρ] with m f
  refine f.trans ?_
  rw [div_le_div_iff₀ t (by linarith : 0 < w n)]
  linarith

theorem Scale.dominates (u : Scale w) :
    ∃ Q, ∀ᶠ n in atTop, ∀ ρ, Region 1 Q n ρ → w n ≤ ρ*V n := by
  obtain ⟨q,h⟩ := u.1
  exact ⟨q,h.mono fun _ a _ c => (le_abs_self _).trans (a.2.trans c.2.1)⟩

end Price
end Gap.Sync

end PD3
