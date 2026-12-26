module

public import PD3.MatchColumn

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Toth34.Slots Conduct MeshLift Current Harmonic
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m R : ℕ}
namespace Panel

variable {p d : ℝ} {D : Probe (Indices 3 n s m) (Point 3 n)}
  {h : Indices 3 n s m → Bool} {Y : Type} [Fintype Y] {c : Y → Point 3 n} {u : Y → Vertex n s m → ℝ}

theorem group_idle (q : Thin D h p) (g : ∀ y, Caloric D.bare D.p (around R (c y)) (u y))
    (d : ℝ) (i : Fin 3) : D.Idle h (totalTrial R d (fun y => around R (c y)) u i) := by
  refine ⟨D.i₀,fun a x _ _ e => sub_eq_zero.mpr ?_⟩
  rw [← D.bare_self,still q a x e _ q.active]
  apply sum_congr rfl
  intro y _
  change spur R d (location R (c y) x) (u y (D.C₀.next a,x)) i =
    spur R d (location R (c y) x) (u y (a,x)) i
  rcases le_or_gt (rise (location R (c y) x)) 0 with b|b
  · rw [spur_zero b,spur_zero b]
  have h := (joint D.p).congr_on fun v s => congrArg (u y) (still q a x e v s)
  rw [Law.const] at h
  rw [← h]
  exact congrArg (fun t => spur R d (location R (c y) x) t i) (g y (a,x) b)

theorem group_cut (e : ∀ y, ∀ z ∈ D.cut, 0 < rise (around R (c y) z) → u y z = 0)
    (hr : 0 < R) (hd : 0 ≤ d) (i : Fin 3) :
    ∀ z ∈ D.cut, totalTrial R d (fun y => around R (c y)) u i z = 0 := by
  intro z hz
  refine sum_eq_zero fun y _ => ?_
  unfold Harmonic.trial
  rcases le_or_gt (rise (around R (c y) z)) 0 with t|t
  · exact spur_zero t ..
  rw [e y z hz t,spur,cap,huber,huber,
    clip_eq (show |(0:ℝ)| ≤ d*(R:ℝ) by rw [abs_zero]; positivity),
    clip_eq (show |(0:ℝ)| ≤ (R:ℝ) by rw [abs_zero]; positivity)]
  ring

theorem group_overlap (j : Injective c) (p : 0 < R) :
    Overlap (fun y => around (I := Indices 3 n s m) R (c y)) ((2*(R:ℝ)+1)^3) := by
  intro z
  refine le_trans ?_ (location_overlap _ p n z)
  exact Nat.cast_le.mpr (card_le_card_of_injOn c
    (fun y h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩) j.injOn)

theorem group_interior (j : Injective c) (a : D.C = table n s m) (vr : 0 < R) (b : 2*(R+2) < side n)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) (q : Thin D h p)
    (g : ∀ y, Caloric D.bare D.p (around R (c y)) (u y))
    (e : ∀ y, ∀ z ∈ D.cut, 0 < rise (around R (c y) z) → u y z = 0)
    (M : Fin 3 → ℝ) (hm : ∀ i, 0 ≤ M i)
    (cost : ∀ (i : Fin 3) (v : Vertex n s m → ℝ),
      (∀ z ∈ D.cut, v z = 0) → D.Idle h v →
      refreshed D (MeshLift.direction i) v ^ 2 ≤ M i * D.bareWork v) :
    (∑ y, Harmonic.loss D.bare D.p R d (around R (c y)) (u y)) ≤
      d * (500*((2*(R:ℝ)+1)^3) * (∑ i, M i) +
        2501 * (∑ y, Harmonic.expense D.bare D.p moving (around R (c y)) (u y))) := by
  refine interior (by exact_mod_cast vr : (1:ℝ) ≤ R) hd hd₁ (fun y => bare_fits a vr b (c y))
    g (by positivity) (group_overlap j vr) M hm ?_
  intro i
  have k := group_cut e vr hd i
  rw [force_refresh a _ k]
  exact cost i _ k (group_idle q g d i)

open Pool

theorem site_group {A : Setup} {o : draw n s m} {l : List (Indices 3 n s m)}
    (a : Ready A l) (v : Pool.usable A l o)
    (j : Injective c) (vr : 0 < R) (b : 2*(R+2) < side n)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (g : ∀ y, Caloric (sample A o).bare (sample A o).p (around R (c y)) (u y))
    (e : ∀ y, ∀ z ∈ (sample A o).cut, 0 < rise (around R (c y) z) → u y z = 0) :
    let T := sample A o
    (∑ y, Harmonic.loss T.bare T.p R d (around R (c y)) (u y)) ≤
      d * (500*volume R * (∑ i, prize A l i o) +
        2501 * (∑ y, Harmonic.expense T.bare T.p moving (around R (c y)) (u y))) := by
  dsimp only
  rw [volume_eq]
  refine group_interior j rfl vr b hd hd₁ (sample_thin a v) g e _ (fun i => prize_nn a i o) ?_
  obtain ⟨h,f,m₀,k,n₀,z,r,hs,hp,hf,hq,l',ord⟩ := a
  exact stage_force h f m₀ k n₀ z r hs hp hf hq ord v.1 v.2

end Panel
end Gap.Sync

end PD3
