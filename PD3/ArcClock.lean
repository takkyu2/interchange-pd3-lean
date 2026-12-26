module

public import PD3.ArcTest
public import PD3.SparseClock

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Slots Toth34.Grid
set_option synthInstance.maxSize 512

theorem near_under {Y : Type} [DecidableEq Y] (A : Finset Y) (f : ↥A → ↥A)
    (g : Y → Y) (h : ∀ x : A, (f x).val = g x.val) (T : Finset ↥A) (t : ℕ) :
    nearCount f T t = nearCount g (T.image Subtype.val) t := by
  have iter (n : ℕ) (x : A) : (f^[n] x).val = g^[n] x.val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',h,ih,iterate_succ_apply']
  have eq (x : A) : soon f T t x ↔ soon g (T.image Subtype.val) t x.val := by
    unfold soon
    simp [← iter,Finset.mem_image,Subtype.val_injective.eq_iff]
  unfold nearCount
  rw [filter_image,card_image_of_injective _ Subtype.val_injective]
  exact congrArg card (filter_congr fun x _ => eq x)

def crowd (s : ℝ) (n b t : ℕ) (T : Finset (Point 3 n)) : Set Ω :=
  {ω | b ≤ nearCount (box s n ω) (T.image Subtype.val) t}

theorem mesh_crowd (s : ℝ) (n b t : ℕ) (T : Finset (Point 3 n)) :
    Tendsto (fun j =>
      let C := clockSchedule 3 n s j (by decide)
      let p := prior s (bonds 3 n) (bin j)
      (joint p).prob fun w => b ≤ nearCount (C.spatial w) T t)
    atTop (𝓝 ((law 3 s).real (crowd s n b t T))) := by
  let P := fun π => b ≤ nearCount π (T.image Subtype.val) t
  let Y (w : Words 3 s) := ind (P (Period.transact (endpoint n) (concatenate s w)))
  have a (ω : Ω) : Y (record s (bonds 3 n) ω) = ind (P (box s n ω)) := by
    have eq : concatenate s (record s (bonds 3 n) ω) =
        Period.ordered (bonds 3 n) (pieces s) ω := by
      rw [Period.ordered,← layers_order s,List.flatMap_map]
      rfl
    unfold Y
    rw [eq,funext (Period.torus_action s n ω)]
  have u := bounded_trial_limit s (bonds 3 n) Y (C := 1) (fun w => by
    unfold Y; rw [abs_of_nonneg (ind_mem _).1]; exact (ind_mem _).2)
  have c : (∫ ω, ind (P (box s n ω)) ∂law 3 s) = (law 3 s).real (crowd s n b t T) :=
    integral_indicator_one (measurable_event s n P)
  simp_rw [a] at u
  rw [c] at u
  apply u.congr'
  refine Eventually.of_forall fun j => ?_
  apply Law.congr
  intro w
  simp only [near_under _ _ _ (enact 3 n s j (by decide) w)]
  rfl

theorem physical_crowd {n b t : ℕ} {H : Horizon} {a : Levels}
    {G : Ground (Point 3 n)} (h : G.edges = net 3 n)
    {D : Spatial G H} (fit : D.Fits a) {s : ℝ} (hs : 8*H.u ≤ s)
    (T : Finset (Point 3 n)) (ht : D.tests T)
    (hc : (t:ℝ)*max a.N₀ (Levels.count T.card a.δ) ≤ V n / 2) :
    (law 3 s).real (crowd s n b t T) ≤
      (T.card.choose b:ℝ) * (a.δ * T.card / b) ^ b := by
  apply le_of_tendsto (mesh_crowd s n b t T)
  filter_upwards [pace_exists (bonds 3 n) G H a hs] with j hj
  obtain ⟨r,time,small⟩ := hj
  let C := clockSchedule 3 n s j (by decide)
  let p := prior s (bonds 3 n) (bin j)
  have hp := r.onePoint fit (clock_windows 3 n s j (by decide) h time) small
  rw [← vol_eq] at hc
  have hv : max a.N₀ (Levels.count T.card a.δ) ≤ vol (Point 3 n) :=
    max_le fit.initial (by linarith [fit.cap T ht,vol_pos (Point 3 n)])
  exact near_test C p a D.tests fit.cap fit.few hp (le_max_left ..) hv
    T ht (le_max_right ..) b t hc

def CrowdTail (s₀ δ : ℝ) (B m : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, s₀ ≤ s → ∀ T : Finset (Point 3 n),
    Sparse (ground 3 n (by decide)) B 2 T →
    ∀ b t : ℕ, (t:ℝ) * (1024*(max m T.card:ℕ)/δ) ≤ V n / 2 →
      (law 3 s).real (crowd s n b t T) ≤ (T.card.choose b:ℝ) * (δ * T.card / b) ^ b

/-- One set of parameters, uniformly over growing deterministic sparse sets
and cutoffs. The number of exceptional inputs is free. -/
theorem crowd_tail :
    ∃ (s₀ δ : ℝ) (B m : ℕ), 0 < s₀ ∧ 0 < δ ∧ 4096 * δ < 1 ∧ 100000 ≤ B ∧
      0 < m ∧ CrowdTail s₀ δ B m ∧ MassTail s₀ δ m := by
  obtain ⟨B,hb,⟨P⟩⟩ := profile_exists
  refine ⟨8*P.s.u,P.a.δ,B,P.a.m,mul_pos (by norm_num) P.s.up,
    P.a.pos,P.a.small.trans_lt P.a.lt,hb,P.a.mpos,?_,fun m hm =>
      profile_tail hb (profileOrder P m hm)⟩
  filter_upwards [scales hb P.a P.s.R] with n hn
  obtain ⟨hr,J,k,h,r⟩ := hn
  let C := chart 3 n (by decide)
  intro s hs T ht b t hc
  apply physical_crowd (G := ground 3 n (by decide)) rfl
    (C.fits h (by decide) (by decide) P r hr) hs T ht
  refine le_trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (Nat.cast_nonneg t)) hc
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_left ..)) (by norm_num)) P.a.pos.le
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right ..)) (by norm_num)) P.a.pos.le

end PD3
