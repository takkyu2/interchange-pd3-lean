module

public import PD3.Transfer

/-!
For a fixed time on a half-line, cycles of order the volume carry at least
1 - 2δ in probability, in the iterated small-cutoff limit. This keeps the
sampling order variable without changing the time or δ.
-/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Slots Toth34.Torus Toth34.Grid
namespace PD3
set_option synthInstance.maxSize 512

theorem physical_tail {n t : ℕ} {H : Horizon} {a : Levels}
    {G : Ground (Point 3 n)} (h : G.edges = net 3 n)
    {D : Spatial G H} (fit : D.Fits a) {s : ℝ} (hs : 8*H.u ≤ s)
    (ht : (t:ℝ)*a.N₀ ≤ V n / 4) :
    badProb s a.δ n t ≤ 8 * (1/2 : ℝ)^a.m := by
  apply le_of_tendsto (mesh_bad s a.δ n t)
  filter_upwards [pace_exists (bonds 3 n) G H a hs] with j hj
  obtain ⟨r,time,small⟩ := hj
  let C := (clockSchedule 3 n s j (by decide)).circuit
  let p := prior s (bonds 3 n) (bin j)
  have hp := r.onePoint fit (clock_windows 3 n s j (by decide) h time) small
  rw [← vol_eq] at ht
  exact (C.deck p).small_tail a D.tests fit.cap fit.few hp fit.initial ht

theorem profile_tail {B : ℕ} (hb : 100000 ≤ B) (P : Profile B) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 8*P.s.u ≤ s → ∀ t : ℕ, (t:ℝ)*P.a.N₀ ≤ V n / 4 →
      badProb s P.a.δ n t ≤ 8 * (1/2 : ℝ)^P.a.m := by
  filter_upwards [scales hb P.a P.s.R] with n hn
  obtain ⟨hr,J,k,h,r⟩ := hn
  let C := chart 3 n (by decide)
  intro s hs t ht
  exact physical_tail (G := ground 3 n (by decide)) rfl
    (C.fits h (by decide) (by decide) P r hr) hs ht

def profileOrder {B : ℕ} (P : Profile B) (m : ℕ) (hm : P.a.m ≤ m) : Profile B :=
  let a : Levels := ⟨P.a.p,P.a.δ,m,P.a.pos,P.a.small,P.a.lt,P.a.mpos.trans_le hm,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by norm_num)) P.a.moment⟩
  ⟨a,P.s,P.n,P.ample,P.radius,P.power,P.intensity_le,P.risk_le,P.small⟩

/-- With physical side n+3 and any fixed order m ≥ m₀, the estimate holds
on every sufficiently large torus and simultaneously for all real s ≥ s₀. -/
def MassTail (s₀ δ : ℝ) (m₀ : ℕ) : Prop :=
  ∀ m : ℕ, m₀ ≤ m → ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, s₀ ≤ s →
    ∀ t : ℕ, (t:ℝ) * (1024*m/δ) ≤ V n / 4 →
      badProb s δ n t ≤ 8 * (1/2 : ℝ)^m

theorem macro_tail :
    ∃ (s₀ δ : ℝ) (m₀ : ℕ), 0 < s₀ ∧ 0 < δ ∧ 4096 * δ < 1 ∧ MassTail s₀ δ m₀ := by
  obtain ⟨B,hb,⟨P⟩⟩ := profile_exists
  refine ⟨8*P.s.u,P.a.δ,P.a.m,mul_pos (by norm_num) P.s.up,
    P.a.pos,P.a.small.trans_lt P.a.lt,?_⟩
  intro m hm
  exact profile_tail hb (profileOrder P m hm)

theorem MassTail.scale {s₀ δ : ℝ} {m₀ : ℕ} (a : MassTail s₀ δ m₀) (hd : 0 < δ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, s₀ ≤ s →
      ∀ t : ℕ, (t:ℝ) ≤ η * V n → badProb s δ n t < ε := by
  obtain ⟨m,hm,hm',hm''⟩ := (((eventually_ge_atTop m₀).and
    ((eventually_gt_atTop (0:ℕ)).and
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).eventually (gt_mem_nhds (show (0:ℝ) < ε/8 by positivity)))))).exists
  let N : ℝ := 1024*m/δ
  have hn : 0 < N := by unfold N; positivity
  refine ⟨1 / (4*N),by positivity,?_⟩
  filter_upwards [a m hm] with n h
  intro s hs t ht
  have l : (t:ℝ) * N ≤ V n / 4 := by
    refine (mul_le_mul_of_nonneg_right ht hn.le).trans_eq ?_
    field_simp
  exact (h s hs t l).trans_lt (by linarith only [show (1/2:ℝ)^m < ε/8 from hm''])

theorem MassTail.sublinear {s₀ δ : ℝ} {m₀ : ℕ} (a : MassTail s₀ δ m₀) (hd : 0 < δ)
    {s : ℝ} (hs : s₀ ≤ s) {t : ℕ → ℕ}
    (ht : Tendsto (fun n => (t n:ℝ) / V n) atTop (𝓝 0)) :
    Tendsto (fun n => badProb s δ n (t n)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le measureReal_nonneg,fun ε he => ?_⟩
  obtain ⟨η,hη,u⟩ := a.scale hd he
  filter_upwards [u, ht.eventually (ge_mem_nhds hη)] with n hn en
  exact hn s hs _ ((div_le_iff₀ (V_pos n)).mp en)

end PD3
