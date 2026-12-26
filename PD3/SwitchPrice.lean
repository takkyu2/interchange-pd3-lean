module

public import PD3.CodedEnvelope

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Gap Gap.Wind Pin TraceArc MarkedCurrent PD3.Dyadic Real
set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {s ε L H : ℝ} {n r : ℕ} {ω : Ω} {σ : State n}

def priceData (s : ℝ) (n r : ℕ) :=
  2 * (r / V n) + 1 / V n + (2 * (spatialLaw s n).E (cap r) + oneMove n)

theorem price_nn (s : ℝ) (n r : ℕ) : 0 ≤ priceData s n r := by
  have v := V_pos n
  have z := (spatialLaw s n).nonneg_E (cap_nn r)
  have := move_pos n
  unfold priceData
  positivity

theorem volume_small : PowerDecay (fun n => 1 / V n) := by
  simp only [one_div]
  exact PowerDecay.inv 1 (by decide) (Eventually.of_forall fun n =>
    by rw [pow_one]; exact sideR_le_vol n)

theorem ratio_small {k : ℕ} (p : 0 < k) {R : ℕ → ℕ}
    (a : ∀ᶠ n in atTop, R n ^ k * side n ≤ volumeN n ^ k) :
    PowerDecay (fun n => (R n:ℝ) / V n) := by
  refine ⟨k,p,?_⟩
  filter_upwards [a] with n h
  rw [abs_of_nonneg (div_nonneg (by positivity) (V_pos n).le),div_pow,
    div_mul_eq_mul_div,div_le_iff₀ (pow_pos (V_pos n) k),one_mul,V,sideR]
  exact_mod_cast h

theorem price_decay :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, 0 < k → ∀ R : ℕ → ℕ,
      (∀ᶠ n in atTop, R n ^ k * side n ≤ volumeN n ^ k) →
        PowerDecay (fun n => priceData s n (R n)) := by
  filter_upwards [short_crest_powers,eventually_gt_atTop 0] with s t hs
  intro k p R d
  obtain ⟨f,dec,ok⟩ := t k p 0
  have a := ratio_small p d
  have c : PowerDecay (fun n => (spatialLaw s n).E (cap (R n))) := by
    refine (dec.add ((rare_leg hs).prod (mod_volume.pow 2)).power).sqrt.mono ?_
    filter_upwards [ok,d,readable,a.limit.eventually (ge_mem_nhds zero_lt_one)]
      with n g m h e
    have z := (div_le_one (V_pos n)).mp e
    apply le_sqrt_of_sq_le
    rw [sq_abs]
    exact (cap_price hs h z).trans (add_le_add (by simpa using g _ m) le_rfl)
  exact ((a.prod (slow_const 2)).add volume_small).add ((c.prod (slow_const 2)).add move_small)

def band (s : ℝ) (n r : ℕ) :=
  (spatialLaw s n).E (fun σ => Pulse.population σ r - Pulse.population σ (2*r))

theorem band_le {a : ℕ} {c e : ℝ} (h : ReturnTest s n a (2*r) c e) (u : a ≤ r) :
    band s n r ∈ Set.Icc 0 (4*(c+e)) := by
  let D (σ : State n) (x : Point 3 n) := ind (Long σ x r) - ind (Long σ x (2*r))
  have range (σ : State n) (x : Point 3 n) :
      D σ x ∈ Set.Icc 0 (clipped x (a+0) (2*r) (fun _ => 1) σ) := by
    have g (m) := long_iff σ.injective (A := univ)
      (fun y _ => mem_univ _) (mem_univ x) m
    simp only [D,clipped,one_mul,Nat.add_zero,between,g]
    simp only [Set.mem_Icc,ind]
    split_ifs <;> first | omega | norm_num
  unfold band Pulse.population
  simp only [← Law.sub]
  rw [Law.swap]
  refine ⟨Law.nonneg_E _ fun x => Law.nonneg_E _ fun σ => (range σ x).1,?_⟩
  refine (Law.mono _ fun x => ?_).trans_eq (Law.const ..)
  have y := h x 0 (fun _ => 1) (fun _ _ _ => rfl) (fun _ => ⟨zero_le_one,le_rfl⟩)
  rw [Law.const,mul_one] at y
  exact (Law.mono _ fun σ => (range σ x).2).trans y
theorem band_decay :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, 0 < k → ∀ R : ℕ → ℕ,
      (∀ᶠ n in atTop, 2*side n ≤ R n) →
      (∀ᶠ n in atTop, (2*R n) ^ k * side n ≤ volumeN n ^ k) →
        PowerDecay (fun n => band s n (R n)) := by
  filter_upwards [return_powers] with s y
  intro k p R b d
  obtain ⟨a,c,e,f,g,z,v⟩ := y k p
  refine ((g.add z.power).prod (slow_const 4)).mono ?_
  filter_upwards [v,room_eventually f,b,d] with n h l i j
  have u : a n ≤ 2*side n := by
    have t : (a n:ℝ) ≤ 2*sideR n := by linarith
    unfold sideR at t
    exact_mod_cast t
  have m := band_le (h.2.2 _ j) (u.trans i)
  rw [abs_of_nonneg m.1]
  exact m.2

end Marks

end PD3
