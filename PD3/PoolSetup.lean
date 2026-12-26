module

public import PD3.PoolLoad

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Pool

open Toth34.Route Toth34.Grid Conduct Canopy Wind Slots MeshLift Current
set_option synthInstance.maxSize 512
variable {n m R : ℕ} {s ρ a b : ℝ} {l : List (Indices 3 n s m)} {o : draw n s m}

/-- Spatial scales for the obstacle estimates and thinning probability. -/
structure Setup where
  B : ℕ
  r : ℕ
  k : ℕ
  p : ℝ

def Ready (A : Setup) (l : List (Indices 3 n s m)) :=
  RangeOK A.B (side n) (Gap.level A.B n) ∧ Ample A.B ∧
  testLevel n+A.r+7 ≤ Gap.level A.B n ∧ 16 ≤ A.B^A.r ∧
  3 ≤ n ∧ Tent.RangeEnd (side n) (lastLevel n) ∧ 2*tariff A.B ≤ 2^A.k ∧
  0 < s ∧ 0 < A.p ∧ A.p ≤ 1/2 ∧ 0 ≤ chance s m ∧
  ∃ l', (table n s m).order = l ++ l'

def usable (A : Setup) (l : List (Indices 3 n s m)) (o : draw n s m) :=
  stage A.B A.r A.p (ceilingW n) l o ∧ 0 < (joint (Flags.rates A.p o.2.1)).mass o.2.2

abbrev sample (A : Setup) (o : draw n s m) := Harmonic.base A.p o

def tracks (A : Setup) (l : List (Indices 3 n s m)) (o : draw n s m)
    (z : (Point 3 n → Point 3 n) × (Point 3 n → ℕ)) :=
  placed (world n) A.B (Gap.level A.B n) (testLevel n)
    (barriers (sample A o) (tor n) l (32*s/A.p) o.2.1) z.1 ∧
  routes (world n) (sample A o) A.B (Gap.level A.B n) (testLevel n) A.r l
    (32*s/A.p) (chance s m) o.2.1 z.1 z.2

def route (A : Setup) (l : List (Indices 3 n s m)) (o : draw n s m) :=
  if g : ∃ z, tracks A l o z then g.choose else (id,fun _ => 0)

variable {A : Setup} {i : Fin 3}

theorem chosen (y : Ready A l) (v : usable A l o) : tracks A l o (route A l o) := by
  obtain ⟨g,a,m₀,b,n₀,z,c,hs,hp,hf,hq,l',ord⟩ := y
  have h := Harmonic.many_pins v.1
  obtain ⟨ψ,η,r,t⟩ := plan (world n) (sample A o) g m₀ b (l := l) (K := 32*s/A.p)
    (h := o.2.1) (q := chance s m) (by rw [Harmonic.barriers_base h]; exact v.1.1)
    (by rw [Harmonic.canopy_base h]; exact v.1.2.1)
  have f : ∃ z, tracks A l o z := ⟨(ψ,η),r,t⟩
  rw [route,dite_eq_left f]
  exact f.choose_spec

theorem sample_thin (y : Ready A l) (v : usable A l o) : Thin (sample A o) o.2.1 A.p := by
  obtain ⟨g,a,m₀,b,n₀,z,c,hs,hp,hf,hq,l',ord⟩ := y
  exact ⟨v.2,rfl,hp,hf⟩

abbrev electric (A : Setup) (i : Fin 3) (o : draw n s m) :=
  (sample A o).compensator (direction i)

def anchor (A : Setup) (l : List (Indices 3 n s m)) (i : Fin 3) (x : Root n s m) :=
  if usable A l x.1 then (sample A x.1).potentialAt (electric A i x.1) ((route A l x.1).1 x.2)
  else 0

def distance (A : Setup) (l : List (Indices 3 n s m)) (i : Fin 3) (x : Root n s m) :=
  if usable A l x.1 then radiusAt (sample A x.1) (tor n) A.B A.r l (32*s/A.p)
    x.1.2.1 (route A l x.1).2 (electric A i x.1) x.2 else 0

def provision (A : Setup) (l : List (Indices 3 n s m)) (i : Fin 3) (o : draw n s m) :=
  meterCost A.B (32*s/A.p) A.p * (4 * payoff A.B A.r A.k A.p (ceilingW n) l i o) +
    loadSum (world n) A.B (testLevel n) A.r (fog A.r A.B A.p l o) (table n s m) o.2.1

theorem distance_nn (A : Setup) (l : List (Indices 3 n s m)) (i : Fin 3) (x : Root n s m) :
    0 ≤ distance A l i x := by
  unfold distance
  split
  · exact Real.sqrt_nonneg _
  exact le_rfl

theorem work_pay (y : Ready A l) (v : usable A l o) (i : Fin 3) :
    (sample A o).bareWork (electric A i o) ≤
      4 * payoff A.B A.r A.k A.p (ceilingW n) l i o := by
  have u := sample_thin y v
  obtain ⟨g,a,m₀,b,n₀,z,c,hs,hp,hf,hq,l',ord⟩ := y
  have t := Harmonic.stage_force g a m₀ b n₀ z c hs hp hf hq ord v.1 v.2 i _
    (potential_zero ((sample A o).bare_grounded u.active) _) (adjusted_idle _ u (direction i))
  have e := (sample A o).bare_nonneg (electric A i o)
  rcases e.eq_or_lt with w|w
  · rw [← w]
    exact mul_nonneg (by norm_num) (payoff_nn _ _ _ hs hp (by unfold ceilingW; positivity) ..)
  apply le_of_mul_le_mul_right _ w
  change refreshed (sample A o) (direction i) (electric A i o) ^ 2 ≤
    _ * (sample A o).bareWork (electric A i o) at t
  unfold electric at t ⊢
  rw [adjusted_work _ u.active] at t ⊢
  linarith only [t]

theorem reserve_pay (y : Ready A l) (v : usable A l o) (i : Fin 3) :
    reserve (world n) (sample A o) A.B (testLevel n) A.r l (32*s/A.p) (chance s m)
      A.p o.2.1 (electric A i o) ≤ provision A l i o := by
  have t := work_pay y v i
  obtain ⟨g,a,m₀,b,n₀,z,c,hs,hp,hf,hq,l',ord⟩ := y
  rw [reserve,Harmonic.canopy_base (Harmonic.many_pins v.1)]
  exact add_le_add (mul_le_mul_of_nonneg_left t (meterCost_nn _ (by positivity) hp)) le_rfl

theorem provision_nn (y : Ready A l) (i : Fin 3) (o : draw n s m) :
    0 ≤ provision A l i o := by
  obtain ⟨g,a,m₀,b,n₀,z,c,hs,hp,hf,hq,l',ord⟩ := y
  unfold provision
  exact add_nonneg (mul_nonneg (meterCost_nn _ (by positivity) hp)
    (mul_nonneg (by norm_num) (payoff_nn _ _ _ hs hp (by unfold ceilingW; positivity) ..)))
    (load_nn ..)

theorem step_guard (y : Ready A l) (i : Fin 3) (d : Fin 3) (x : Root n s m) :
    |slope moveRoot (anchor A l i) d x| ≤ distance A l i x := by
  obtain ⟨o,x⟩ := x
  change |anchor A l i (o,atPos (stride d 1) x) - anchor A l i (o,x)| ≤ distance A l i (o,x)
  by_cases v : usable A l o
  · simp only [anchor,distance,ite_eq_left v]
    have f := (chosen y v).2
    obtain ⟨g,a,m₀,b,n₀,z,c,hs,hp,hf,hq,l',ord⟩ := y
    refine anchor_step (world n) _ g a (by omega) b f _ ?_
    have e := at_dist x (stride_small d 1)
    rwa [at_zero] at e
  simp [anchor,distance,v]

end Gap.Pool

end PD3
