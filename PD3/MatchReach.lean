module

public import PD3.MatchConstant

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
namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}

open Canopy

def radius (A : Setup) (K : ℕ) := Conduct.reach A.B (K+1+A.r) + 1

theorem radius_mono (u : Ready A l) {i : ℕ} (h : i ≤ K) :
    radius A i ≤ radius A K := by
  have := u.1.base
  exact Nat.succ_le_succ (Conduct.reach_mono (by omega) (by omega))

theorem buffer_le (u : Ready A l) (K : ℕ) : buffer A K ≤ radius A K := by
  have t := travel_width u.1.base u.2.2.2.1 (i := K) rfl
  unfold buffer Panel.radius
  omega

def supportAt (A : Setup)
    (x : Root n s m) (r : ℕ) (f : Vertex n s m → ℝ) :=
  ∀ y, (tor n).dist x.2 y ≤ r → ConstantAt (sample A x.1) f y

def guide (A : Setup) (l : List (Indices 3 n s m)) (x : Root n s m)
    (f : Vertex n s m → ℝ) := (sample A x.1).potentialAt f ((route A l x.1).1 x.2)

def Reaches (A : Setup) (l : List (Indices 3 n s m)) (x : Root n s m)
    (i : Indices 3 n s m) :=
  ∃ t, visitFree (world n) A.B (Gap.level A.B n) (A.B^A.r)
    (fog A.r A.B A.p l x.1) ((sample A x.1).truePerm^[t] (i,x.2))

theorem reaches_pin (a : Ready A l) (w : Pool.usable A l x.1)
    (h : emptyAt (radius A K) x) (d : reachAt A l x ≤ K)
    (v : (i,x.2) ∉ (sample A x.1).unmarked) :
    Reaches A l x i := by
  let T := sample A x.1
  let z := (i,x.2)
  have edges (j) : T.C.edge j ∈ (tor n).edges :=
    mem_image.mpr ⟨j.2.1,mem_univ _,rfl⟩
  unfold Reaches
  rw [← Harmonic.canopy_base (Harmonic.many_pins w.1)]
  by_contra! f
  obtain ⟨j,t⟩ : Live T.truePerm T.P z := of_not_not (mt (mem_dead ..).mpr v)
  rw [← iterate_succ_apply] at t
  have e := before_exit (world n) T edges ((chosen a w).2 x.2).2.1 (z := z)
    (j+1) (fun k _ => f k) _ le_rfl
  exact empty_hit w h (e.trans ((buffer_le a _).trans (radius_mono a d))) t

variable {f : Vertex n s m → ℝ}

theorem guide_matches (a : Ready A l) (w : Pool.usable A l x.1)
    (d : reachAt A l x ≤ K) (e : supportAt A x (radius A K) f)
    (v : (i,x.2) ∉ (sample A x.1).unmarked) (t : Reaches A l x i) :
    f (i,x.2) = guide A l x f := by
  let T := sample A x.1
  have edges (j) : T.C.edge j ∈ (tor n).edges :=
    mem_image.mpr ⟨j.2.1,mem_univ _,rfl⟩
  unfold Reaches at t
  rw [← Harmonic.canopy_base (Harmonic.many_pins w.1)] at t
  have y := (chosen a w).2 x.2
  have th := sample_thin a w
  have r := radius_mono a d
  obtain ⟨g,u,m₀,b,_,_,_,_,_,_,hq,l',ord⟩ := a
  exact constant_approach th ord g u (by have := y.1; omega) b hq edges y.2.1 v
    (((tor n).self _).le.trans (Nat.zero_le _)) t (fun z m => e z (m.trans r))

theorem guide_near (a : Ready A l) (w : Pool.usable A l x.1)
    (d : reachAt A l x ≤ K) (e : supportAt A x (radius A K) f)
    {y : Point 3 n} (dy : (tor n).dist x.2 y ≤ 1) :
    guide A l (x.1,y) f = guide A l x f := by
  have y₀ := (chosen a w).2
  have th := sample_thin a w
  have r := radius_mono a d
  obtain ⟨g,u,m₀,b,_,_,_,_,_,_,_,l',ord⟩ := a
  have t := neighbor_price (world n) (sample A x.1) g u (by omega) b y₀ f dy
  unfold localTravel at t
  have hz := t.trans_eq (travel_zero th ord (fun z m => e z (m.trans r)))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))

theorem previous {M : ℕ} (h : Close (M+1) 0 v) :
    ∃ z, Close M 0 z ∧ Close 1 z v := by
  let z : Vec := fun j => if 0 < v j then v j - 1 else if v j < 0 then v j + 1 else 0
  refine ⟨z,fun j => ?_,fun j => ?_⟩ <;>
    have t := h j <;> simp only [z,Pi.zero_apply,abs_le] at * <;> split_ifs <;> omega

theorem chain_equal {g : Vec → ℝ} (h : Close R 0 z)
    (e : ∀ u v, Close R 0 u → Close 1 u v → g v = g u) : g z = g 0 := by
  induction R generalizing z with
  | zero =>
    have m : z = 0 := by ext i; have := abs_le.mp (h i); omega
    rw [m]
  | succ R ih =>
    obtain ⟨y,b,q⟩ := previous h
    exact (e y z (b.mono (Nat.le_succ _)) q).trans
      (ih b (fun u v w => e u v (w.mono (Nat.le_succ _))))

theorem constant_box (a : Ready A l) (w : Pool.usable A l x.1)
    (h : Neighbors R (short A l K) x)
    (g : emptyAt (R + radius A K) x)
    (b : supportAt A x (R + radius A K) f)
    (e : Close R 0 z) (m₀ : (i,place x z) ∉ (sample A x.1).unmarked) :
    f (i,place x z) = guide A l x f := by
  have d (u : Vec) (v : Close R 0 u) :
      supportAt A (moveRoot u x) (radius A K) f :=
    fun y t => b y ((world n).triangle (place_dist x v) t)
  have t : emptyAt (radius A K) (moveRoot z x) := by
    intro y j
    have u := j.translate z
    rw [zero_add] at u
    simpa only [place,moveRoot,at_add] using g _ (e.tri u)
  have r := reaches_pin a (x := moveRoot z x) w t (h z e w) (i := i) m₀
  refine (guide_matches (x := moveRoot z x) (i := i) (K := K) (f := f) a w (h z e w) (d z e) m₀ r).trans ?_
  have y := chain_equal (g := fun c => guide A l (moveRoot c x) f) e (fun u v i j =>
    guide_near (x := moveRoot u x) (K := K) (f := f) a w (h u i w) (d u i) (at_dist x.2 j))
  simpa only [moveRoot,at_zero] using y

end Panel
end Gap.Sync

end PD3
