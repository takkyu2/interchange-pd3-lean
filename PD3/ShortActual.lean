module

public import PD3.LinkMean

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Dyadic
open Gap Gap.Wind Pin TraceArc MarkedCurrent
set_option synthInstance.maxSize 512
variable {s c e : ℝ} {n a M i j t : ℕ} {ω : Ω} {x y : Point 3 n}

def shortMax (s : ℝ) (n M : ℕ) (d : Fin 3) (ω : Ω) : ℝ :=
  (sites 3 n).sup' (sites_nonempty n) fun x =>
    (range (min M (lastTime n (box s n ω) x)+1)).sup' (included _) fun i => |(S s n ω x i d:ℝ)|

theorem short_meas (s : ℝ) (n M : ℕ) (d : Fin 3) : Measurable (shortMax s n M d) :=
  measurable_obs s n fun _ ρ g =>
    (sites 3 n).sup' (sites_nonempty n) fun x =>
      (range (min M (lastTime n ρ x)+1)).sup' (included _) fun i =>
        |(((∑ k ∈ range i, g (ρ^[k] x)) d:ℤ):ℝ)|

theorem short_eq (s : ℝ) (n M : ℕ) (d : Fin 3) (ω : Ω) :
    ∃ x ∈ sites 3 n, ∃ t ≤ min M (lastTime n (box s n ω) x),
      shortMax s n M d ω = |(S s n ω x t d:ℝ)| := by
  unfold shortMax
  obtain ⟨x,h,e⟩ := exists_mem_eq_sup' (sites_nonempty n) (fun x =>
    (range (min M (lastTime n (box s n ω) x)+1)).sup' (included _) (fun i => |(S s n ω x i d:ℝ)|))
  obtain ⟨i,b,t⟩ := exists_mem_eq_sup' (included (min M (lastTime n (box s n ω) x)))
    (fun i => |(S s n ω x i d:ℝ)|)
  exact ⟨x,h,i,Nat.le_of_lt_succ (mem_range.mp b),e.trans t⟩

theorem le_shortMax (s : ℝ) (n M : ℕ) (d : Fin 3) (ω : Ω) {x : Loc} (hx : x ∈ sites 3 n)
    {t : ℕ} (b : t ≤ min M (lastTime n (box s n ω) x)) : |(S s n ω x t d:ℝ)| ≤ shortMax s n M d ω :=
  (le_sup' (fun i => |(S s n ω x i d:ℝ)|) (mem_range.mpr (Nat.lt_succ_of_le b))).trans
    (le_sup' (fun x => (range (min M (lastTime n (box s n ω) x)+1)).sup' (included _)
      fun i => |(S s n ω x i d:ℝ)|) hx)

end Dyadic

namespace Dyadic
open Gap Gap.Wind Pin TraceArc MarkedCurrent
set_option synthInstance.maxSize 512
variable {s c e : ℝ} {n a M i j t : ℕ} {ω : Ω} {x y : Point 3 n}

def shortCrest (s : ℝ) (n M : ℕ) (ω : Ω) := shortMax s n M 0 ω ^ 2 / V n

theorem short_bounds (s : ℝ) (n M : ℕ) (ω : Ω) :
    shortCrest s n M ω ∈ Set.Icc 0 (crest s n ω) := by
  obtain ⟨x,h,i,b,v⟩ := short_eq s n M 0 ω
  have k := le_maximum s n 0 ω h (b.trans (min_le_right ..))
  rw [shortCrest,v]
  exact ⟨div_nonneg (sq_nonneg _) (V_pos n).le,
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) k _) (V_pos n).le⟩

theorem short_int_pow (hs : 0 < s) (n M e : ℕ) :
    Integrable (fun ω => shortCrest s n M ω ^ (e+1)) (law 3 s) := by
  have y : Measurable (shortCrest s n M) := ((short_meas s n M 0).pow_const 2).div_const _
  refine (crest_power_int hs n e).mono' (y.pow_const _).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  obtain ⟨u,v⟩ := short_bounds s n M ω
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg u _)]
  exact pow_le_pow_left₀ u v _

theorem short_fits (x : Point 3 n) (b : t ≤ life s n x.val ω) :
    Set.InjOn (fun j => (physical s n ω)^[j] x) ↑(range t) ∧
      Long (box s n ω) x.val (t-1) ∧ Nat.log 2 (t+1) ≤ scales n := by
  have z : 0 < life s n x.val ω := card_pos.mpr ⟨_,self_mem _ x.property⟩
  have h := (duration s n ω x.property (t-1)).mpr (by omega)
  have k : Long (physical s n ω) x (t-1) := (Pulse.long_physical ..).mpr h
  have d : t ≤ volumeN n :=
    b.trans ((card_le_card (filter_subset ..)).trans_eq (size_eq n))
  exact ⟨(initial_inj (physical s n ω).injective k).mono
    (Finset.coe_subset.mpr (range_mono (by omega))),h,Nat.log_mono_right (Nat.succ_le_succ d)⟩

theorem per_path (x : Point 3 n) (b : t ≤ life s n x.val ω) (m : t ≤ M)
    (z : peak s n 0 ω ≤ rangeStep n) (a : ℕ) :
    (S s n ω x.val t 0:ℝ)^4 ≤
      (4*((a:ℝ)+2)*peak s n 0 ω)^4 +
        (4:ℝ)^4 * (4*scales n)^2 * closeAmount a M (physical s n ω) := by
  obtain ⟨u,v,d⟩ := short_fits x b
  refine excursion_bound (fun j => (S s n ω x.val j 0:ℝ)) (by simp [S])
    (peak_nonneg ..) ?_ u m d (weight_nn _) ?_ a
  · intro i j
    rw [leg_sum,Pi.add_apply,Int.cast_add,add_sub_cancel_left]
    exact S_bound (iterate_mem (box_mem s n ω) x.property i) j 0
  intro i j g
  rw [weight_true z,iterate_physical]
  exact (leg_diff s n ω x.val j i g v).le

theorem short_good (z : peak s n 0 ω ≤ rangeStep n) (a M : ℕ) :
    shortCrest s n M ω ^ 2 ≤ (4*((a:ℝ)+2)*peak s n 0 ω)^4 / V n^2 +
      4^4 * readClose a M (physical s n ω) := by
  obtain ⟨x,h,i,b,e⟩ := short_eq s n M 0 ω
  have l := per_path ⟨x,h⟩ (b.trans (min_le_right ..)) (b.trans (min_le_left ..)) z a
  rw [shortCrest,e,sq_abs,div_pow,←pow_mul,readClose,← mul_div_assoc,
    ← add_div,← mul_assoc]
  exact div_le_div_of_nonneg_right l (sq_nonneg _)

end Dyadic

end PD3
