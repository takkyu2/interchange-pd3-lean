module

public import PD3.SoftWindow
public import PD3.WindingLimit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

variable {s K : ℝ}

theorem RankedEnds.weight_ratio (h : RankedEnds s K) (hs : 0 < s) (hθ : 0 < theta 3 s) (a : ℝ) :
    Tendsto (fun n => a * (Nm s n / V n / theta 3 s)) atTop (𝓝 a) := by
  have lim : Tendsto (fun n => Nm s n / V n) atTop (𝓝 (theta 3 s)) :=
    (h.ranked wiener_probability).mass hs
  simpa [div_self hθ.ne'] using (lim.div_const (theta 3 s)).const_mul a

theorem window_continuity (a b K : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hf0 : f 0 = a) (hg0 : g 0 = b) :
    Tendsto (fun δ => K*windowFactor (f δ) (g δ)) (𝓝[>] 0) (𝓝 (K*windowFactor a b)) := by
  have c : Continuous (fun δ => K*windowFactor (f δ) (g δ)) := by unfold windowFactor; fun_prop
  simpa only [hf0,hg0] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

theorem RankedEnds.window (h : RankedEnds s K) (hs : 0 < s) (hθ : 0 < theta 3 s)
    (hK : 0 ≤ K) (hu : MomentUpper s (K/2) 1) : WindowLimit s K := by
  intro a b ha hab hb
  have t := h.weight_ratio hs hθ
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ 2*δ < a ∧ 4*δ < b-a ∧ 2*δ < 1-b := by
    let r := min (a/2) (min ((b-a)/4) ((1-b)/2))
    have hr : 0 < r := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with x hx hx'
    obtain ⟨e,f,g⟩ := (show x < a/2 ∧ x < (b-a)/4 ∧ x < (1-b)/2 by
      simpa only [r,Set.mem_Iio,lt_min_iff] using hx')
    exact ⟨hx,by linarith,by linarith,by linarith⟩
  have lim (c d δ : ℝ) := h.tilt_limit hs hK hu
    (f := fun x => soft δ c d (x/theta 3 s))
    ((soft_cont ..).comp (continuous_id'.div_const _)) (fun _ => soft_unit ..)
  apply tendsto_order.mpr
  constructor
  · intro y hy
    have w := window_continuity a b K (fun δ => a+2*δ) (fun δ => b-2*δ)
      (by fun_prop) (by fun_prop) (by ring) (by ring)
    obtain ⟨δ,⟨hd,ea,ed,eb⟩,ey⟩ := (hδ.and (w.eventually (lt_mem_nhds hy))).exists
    have q := (intensity_sandwich (a := a+2*δ) (b := b-2*δ) hK hθ hd
      (by linarith) (by linarith) (by linarith)).1
    filter_upwards [(lim _ _ _).eventually (lt_mem_nhds (lt_of_lt_of_le ey q)),
      (t a).eventually (gt_mem_nhds (show a < a+δ by linarith)),
      (t b).eventually (lt_mem_nhds (show b-δ < b by linarith))] with n hn h1 h2
    refine lt_of_lt_of_le hn (integral_mono (tilt_int hs n (fun _ => soft_unit ..))
      (window_integrable hs a b n) ?_)
    rw [window_as_tilt s a b n hθ]
    exact fun ω => tilt_mono s n (fun _ => (soft_le_hard hd _ _ _).trans
      (hard_mono (by linarith) (by linarith) _)) ω
  intro y hy
  have w := window_continuity a b K (fun δ => a-δ-δ) (fun δ => b+δ+δ)
    (by fun_prop) (by fun_prop) (by ring) (by ring)
  obtain ⟨δ,⟨hd,ea,ed,eb⟩,ey⟩ := (hδ.and (w.eventually (gt_mem_nhds hy))).exists
  have q := (intensity_sandwich (a := a-δ) (b := b+δ) hK hθ hd
    (by linarith) (by linarith) (by linarith)).2
  filter_upwards [(lim _ _ _).eventually (gt_mem_nhds (lt_of_le_of_lt q ey)),
    (t a).eventually (lt_mem_nhds (show a-δ < a by linarith)),
    (t b).eventually (gt_mem_nhds (show b < b+δ by linarith))] with n hn h1 h2
  refine lt_of_le_of_lt (integral_mono (window_integrable hs a b n)
    (tilt_int hs n (fun _ => soft_unit ..)) ?_) hn
  rw [window_as_tilt s a b n hθ]
  exact fun ω => tilt_mono s n (fun _ => (hard_mono h1.le h2.le _).trans
    (hard_le_soft hd _ _ _)) ω

theorem RankedEnds.first_of_upper (h : RankedEnds s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (K/2) 1) :
    Tendsto (fun n => ∫ ω, Phi s n ω ∂law 3 s) atTop (𝓝 (K/2)) := by
  have hi : Integrable (fun z => phiInf K z ^ 1) target := by simpa using (target_first hK).1
  apply tendsto_order.mpr
  refine ⟨fun b hb => ?_,fun b hb => by simpa using hu b hb⟩
  have a := h.lower_moment hs hK hi (b := b) (by simpa [(target_first hK).2] using hb)
  simpa using a

theorem WindowLimit.finite (w : WindowLimit s K)
    (t : Tendsto (fun n => ∫ ω, Phi s n ω ∂law 3 s) atTop (𝓝 (K/2))) : FiniteWindow s := by
  intro a b ha hab hb
  have h := (w a b ha hab hb).sub ((t.const_mul 2).mul_const (windowFactor a b))
  rwa [show K*windowFactor a b - 2*(K/2)*windowFactor a b = 0 by ring] at h

theorem RankedEnds.finite_window (h : RankedEnds s K) (hs : 0 < s) (hθ : 0 < theta 3 s)
    (hK : 0 ≤ K) (hu : MomentUpper s (K/2) 1) : FiniteWindow s :=
  (h.window hs hθ hK hu).finite (h.first_of_upper hs hK hu)

end PD3
