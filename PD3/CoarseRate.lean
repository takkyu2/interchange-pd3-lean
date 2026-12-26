module

public import PD3.CoarseSlope

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

variable {D J : Finset I} {M t z m K θ : ℝ} {f : I → ℝ}

variable {g : I → ℝ} {u N : ℝ}

def keepRate (N : ℝ) := 2*1*(1+2*((N+1)^6)*(2*(N*1)*(N*1)+2*1*1))
def currentRate (N m θ : ℝ) :=
  let c := N*(N*(2*1*1)) + N*1
  2*(|θ| *m)*(2*c*c)
def energyRate (N : ℝ) :=
  let c := N*(2*1*1)
  N*(2*c*c) + N*(2*1*1)
def scoreRate (K t A Y : ℝ) :=
  2*(A+|K|)*(Y+|K|) + 2*|t| *(2*A*A + 1) + 2*(2*(Y+|K|)*(Y+|K|))*(1/8)
def witnessRate (N m θ t K : ℝ) :=
  2*keepRate N * scoreRate K t (currentRate N m θ) (energyRate N)

theorem indicator_slope (p : 0 ≤ u) (a : Prop) : Slope u 1 (ind a) (ind a) :=
  Slope.fixed p (by rw [abs_of_nonneg (ind_mem _).1]; exact (ind_mem _).2)

theorem keep_slope (S J : Finset I) (m θ t : ℝ) (p : 0 ≤ u)
    (h : ∀ i, Slope u 1 (f i) (g i)) :
    Slope u (keepRate (Fintype.card I)) (keep S J m θ t f) (keep S J m θ t g) := by
  have w : |width J ^ 6| ≤ ((Fintype.card I:ℝ)+1)^6 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (width_pos _).le
      (add_le_add (Nat.cast_le.mpr (card_le_univ J)) le_rfl) _
  exact (indicator_slope p _).mul ((Slope.fixed p (by norm_num : |(1:ℝ)| ≤ 1)).sub
    ((Slope.fixed p w).mul ((Slope.sum S f g p zero_le_one h).sq.add (high_lip p h)))).posPart

theorem collect_slope (S B : Finset I) (σ : Perm I) (p : 0 ≤ u)
    (h : ∀ i, Slope u 1 (f i) (g i)) (a : I) :
    Slope u (Fintype.card I*(2*1*1)) (collect S B f σ a) (collect S B g σ a) :=
  Slope.sum S _ _ p (by norm_num) fun i => (indicator_slope p _).mul (h i)

omit [Fintype I] in
theorem normalized_eq (S B D : Finset I) (m θ : ℝ) (f : I → ℝ) (σ : Perm I) :
    normalized S B D m θ f σ = θ*m*(T B (collect S B f σ)+T D f)^2 := by
  rw [normalized,adjusted,← mul_assoc,div_mul_cancel₀ _ (width_pos B).ne']

theorem normalized_slope (S B D : Finset I) (σ : Perm I) (θ : ℝ) (r : 0 ≤ m) (p : 0 ≤ u)
    (h : ∀ i, Slope u 1 (f i) (g i)) :
    Slope u (currentRate (Fintype.card I) m θ)
      (normalized S B D m θ f σ) (normalized S B D m θ g σ) := by
  rw [normalized_eq,normalized_eq]
  have l := Slope.sum B _ _ p (by positivity) (collect_slope S B σ p h)
  exact (Slope.fixed p (show |θ*m| ≤ |θ| *m by rw [abs_mul,abs_of_nonneg r])).mul
    (l.add (Slope.sum D f g p zero_le_one h)).sq

theorem joined_slope (S B D : Finset I) (σ : Perm I) (p : 0 ≤ u)
    (h : ∀ i, Slope u 1 (f i) (g i)) :
    Slope u (energyRate (Fintype.card I)) (joined S B D f σ) (joined S B D g σ) :=
  (Slope.sum B _ _ p (by positivity) (fun i => (collect_slope S B σ p h i).sq)).add
    (Slope.sum D _ _ p (by norm_num) fun i => (h i).sq)

theorem score_slope {A Y x x' y y' : ℝ} (K t : ℝ)
    (p : 0 ≤ u) (a : Slope u A x x') (b : Slope u Y y y') :
    Slope u (scoreRate K t A Y) (score K t x y) (score K t x' y') := by
  have k := Slope.fixed p (le_refl |K|)
  have d := Slope.fixed p (show |(1:ℝ)| ≤ 1 by norm_num)
  have c := Slope.fixed p (show |(1:ℝ)/8| ≤ 1/8 by norm_num)
  rw [score,score,div_eq_mul_one_div ((y-K)^2) 8,div_eq_mul_one_div ((y'-K)^2) 8]
  exact (((a.sub k).mul (b.sub k)).sub
    ((Slope.fixed p (le_refl |t|)).mul (a.sq.add d))).sub ((b.sub k).sq.mul c)

theorem witness_slope (J S : Finset I) (σ : Perm I) (θ t K : ℝ)
    (r : 0 ≤ m) (p : 0 ≤ u) (h : ∀ i, |f i-g i| ≤ u) :
    Slope u (witnessRate (Fintype.card I) m θ t K)
      (witness J m θ t K S σ f) (witness J m θ t K S σ g) := by
  have l (i) : Slope u 1 ((truncateAt 1 ∘ f) i) ((truncateAt 1 ∘ g) i) :=
    ⟨truncate_unit zero_le_one _,truncate_unit zero_le_one _,
      by rw [one_mul]; exact (truncate_lip ..).trans (h i)⟩
  rw [witness_truncate J m θ t K S σ f,witness_truncate J m θ t K S σ g]
  exact (keep_slope S J m θ t p l).mul (score_slope K t p
    (normalized_slope S _ _ σ θ r p l) (joined_slope S _ _ σ p l))

def probe (J : Finset I) (m θ t K : ℝ) : Payoff I :=
  fun S σ _ f => witness J m θ t K S σ f

theorem probe_valid (J : Finset I) (θ t K : ℝ) (r : 0 ≤ m) :
    let A := witnessRate (Fintype.card I) m θ t K
    BoundedTest (probe J m θ t K) A ∧ Regular (probe J m θ t K) A := by
  constructor
  · intro S σ _ f
    exact (witness_slope (f := f) (g := f) J S σ θ t K r (le_refl 0)
      (by simp)).1
  intro S σ _ f _ g v w p q _ h
  exact (witness_slope J S σ θ t K r (add_nonneg p q)
    (fun i => (h i).trans (le_add_of_nonneg_left p))).2.2

open Gap.Wind

theorem witnessRate_slow {w v : ℕ → ℝ} (a : Polylog w) (b : Polylog v) (θ t K : ℝ) :
    Polylog (fun n => witnessRate (w n) (v n) θ t K) := by
  have o := slow_const 1
  have d := slow_const 2
  have x := (a.mul ((d.mul o).mul o))
  have y := (a.mul x).add (a.mul o)
  have l := (d.mul o).mul (o.add ((d.mul ((a.add o).pow 6)).mul
    (((d.mul (a.mul o)).mul (a.mul o)).add ((d.mul o).mul o))))
  have j := (d.mul ((slow_const |θ|).mul b)).mul ((d.mul y).mul y)
  have v := (a.mul ((d.mul x).mul x)).add x
  have k := slow_const |K|
  have u := v.add k
  exact (d.mul l).mul ((((d.mul (j.add k)).mul u).add
    ((d.mul (slow_const |t|)).mul (((d.mul j).mul j).add o))).add
      ((d.mul ((d.mul u).mul u)).mul (slow_const (1/8))))

theorem witnessRate_nn {N : ℝ} (θ t K : ℝ) (v : 0 ≤ N) (a : 0 ≤ m) :
    0 ≤ witnessRate N m θ t K := by
  unfold witnessRate keepRate scoreRate currentRate energyRate
  dsimp only
  positivity

end Coarse
end Marks

end PD3
