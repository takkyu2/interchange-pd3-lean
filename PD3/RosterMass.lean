module

public import PD3.SnapMix

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind Pulse Pin TraceArc MarkedCurrent PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s : ℝ} {n r : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {W : Finset I → ℕ → ℝ}

theorem gap_le {a : ℕ} {c e : ℝ} (h : ReturnTest s n a r c e) (u : a ≤ 2*side n) (b : 2*side n ≤ r) :
    torusTail 3 s (2*side n) n - torusTail 3 s r n ∈ Set.Icc 0 (4*(c+e)) := by
  let D (σ : State n) (x : Point 3 n) := ind (Long σ x (2*side n)) - ind (Long σ x r)
  have range (σ : State n) (x : Point 3 n) :
      D σ x ∈ Set.Icc 0 (clipped x (a+0) r (fun _ => 1) σ) := by
    have g (m) := long_iff σ.injective (A := univ)
      (fun y _ => mem_univ _) (mem_univ x) m
    simp only [D,clipped,one_mul,Nat.add_zero,between,g]
    simp only [Set.mem_Icc,ind]
    split_ifs <;> first | omega | norm_num
  have eq (l) : torusTail 3 s l n =
      (spatialLaw s n).E (fun σ => Pulse.population σ l) := by
    rw [spatial_E]
    simp only [population_eq]
    exact (mass_expectation s n l).2.symm
  rw [eq,eq,← Law.sub]
  unfold Pulse.population
  simp only [← Law.sub]
  rw [Law.swap]
  refine ⟨Law.nonneg_E _ fun x => Law.nonneg_E _ fun σ => (range σ x).1,?_⟩
  refine (Law.mono _ fun x => ?_).trans_eq (Law.const ..)
  have y := h x 0 (fun _ => 1) (fun _ _ _ => rfl) (fun _ => ⟨zero_le_one,le_rfl⟩)
  rw [Law.const,mul_one] at y
  exact (Law.mono _ fun σ => (range σ x).2).trans y

theorem gap_power : ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R →
    PowerDecay (fun n => torusTail 3 s (2*side n) n - torusTail 3 s (R n) n) := by
  filter_upwards [return_powers] with s h
  rintro k R ⟨p,t⟩
  obtain ⟨a,c,e,f,g,z,v⟩ := h k p
  refine ((g.add z.power).prod (slow_const 4)).mono ?_
  filter_upwards [v,room_eventually f,t] with n w l j
  have u : a n ≤ 2*side n := by
    have t : (a n:ℝ) ≤ 2*sideR n := by linarith
    unfold sideR at t
    exact_mod_cast t
  have m := gap_le (w.2.2 (R n) ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (show R n ≤ 2*R n by omega) k)).trans j.2)) u
    (le_trans (by rw [_root_.sq]; exact Nat.mul_le_mul_right _ (by unfold side; omega)) j.1)
  rw [abs_of_nonneg m.1]
  exact m.2

theorem long_centered (hs : 0 < s) (v : ℝ) (n M k : ℕ) (h : k ≤ M) :
    (∫ ω : Ω, (longFraction n (box s n ω) M - v)^2 ∂law 3 s) ≤
      (torusTail 3 s k n ^ 2 + 12*s*k^2 / V n) -
        2*v * torusTail 3 s M n + (v)^2 := by
  let F := fun ω : Ω => longFraction n (box s n ω) M
  have i := (mass_expectation (dim := 3) s n M).1
  have q := (long_square s n M).1
  have b := (integral_mono q (long_square s n k).1 fun ω =>
    pow_le_pow_left₀ (by unfold longFraction; positivity) (longFraction_mono s n ω h) 2).trans
      (long_variance hs n k)
  change (∫ ω, (F ω-v)^2 ∂law 3 s) ≤ _
  have e : (fun ω => (F ω-v)^2) =
      (fun ω => F ω^2 - 2*v * F ω + v^2) := by ext; ring
  rw [e,integral_add (f := fun ω => F ω^2 - 2*v * F ω)
      (q.sub (i.const_mul _)) (integrable_const _),
    integral_sub q (i.const_mul (2*v)),integral_const_mul,integral_const,
    probReal_univ,one_smul]
  rw [(mass_expectation (dim := 3) s n M).2]
  exact add_le_add (sub_le_sub b le_rfl) le_rfl

theorem centered_algebra {a t b e : ℝ} (u : t ≤ b) (v : b ≤ a)
    (p : 0 ≤ t) (q : a ≤ 1) (h : 0 ≤ e) (i : e ≤ 1) :
    a^2 - 2*(e+b)*t + (e+b)^2 ≤ 4*(a-t) + 2*e := by
  nlinarith only [show 0 ≤ (a-t)*(2-a-t) from
    mul_nonneg (by linarith) (by linarith),show 0 ≤ (e+b-t)*(2-(e+b-t)) from
    mul_nonneg (by linarith) (by linarith),v]

def drift (s : ℝ) (n r : ℕ) (ω : Ω) :=
  population (physical s n ω) r - Nm s n / V n

theorem drift_int (s : ℝ) (n r : ℕ) (j : ℕ) :
    Integrable (fun ω => |drift s n r ω| ^ j) (law 3 s) :=
  state_integrable s n (fun σ => |population σ r - Nm s n / V n|^j)

theorem drift_power :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R →
      PowerDecay (fun n => ∫ ω, drift s n (R n) ω^2 ∂law 3 s) := by
  filter_upwards [gap_power,eventually_gt_atTop 0] with s h hs
  intro k R z
  have t := h k R z
  have i : PowerDecay (fun n => 1 / (side n:ℝ)) := by
    simp only [one_div]
    exact PowerDecay.inv 1 (by decide) (Eventually.of_forall fun n => by rw [pow_one]; rfl)
  refine ((t.prod (slow_const 4)).add (i.prod (slow_const (2+48*s)))).mono ?_
  filter_upwards [z.2] with n b
  have l : 2 * side n ≤ square n := by
    rw [square,_root_.sq]
    exact Nat.mul_le_mul_right _ (by unfold side; omega)
  have o := sideR_ge n
  unfold sideR at o
  have m := centered_algebra (tail_anti s n (show square n ≤ R n from b.1))
    (tail_anti s n l) measureReal_nonneg measureReal_le_one
    (show 0 ≤ 1 / (side n:ℝ) by positivity) ((div_le_one (by linarith : (0:ℝ) < side n)).mpr (by linarith))
  rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  simp only [drift,population_eq]
  refine (long_centered hs _ _ _ _ (l.trans b.1)).trans ?_
  rw [Nm_eq,vol_cube,sideR,Nat.cast_mul,Nat.cast_ofNat]
  have w : 12*s*(2*(side n:ℝ))^2 / (side n:ℝ)^3 = 48*s*(1/(side n:ℝ)) := by
    have := side_pos n
    field_simp
    ring
  linarith only [m,w]

end Marks

end PD3
