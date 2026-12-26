module

public import PD3.CoarseActual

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

open Gap Gap.Wind Pin Pulse TraceArc MarkedCurrent PD3.Dyadic VectorOrder
variable {s ρ : ℝ} {n r k Q q₀ : ℕ} {R : ℕ → ℕ} {ω : Ω}
  {P : Finset (Point 3 n)} {x : I → Point 3 n} {c : Bool}

variable {L : ℝ}

def protectedTest (s : ℝ) (n r : ℕ) (c : Bool) (m θ t K L : ℝ)
    (P : Finset (Point 3 n)) (ω : Ω) :=
  let X := statistic s n c m θ t K P ω
  X + X^2/L + L*missFit s n r m θ t P ω

theorem recover {y w : ℝ} (p : 0 < L) (a : 0 ≤ w) (b : w ≤ 1) :
    w*y ≤ y + y^2/L + L*(1-w) := by
  have k := sub_nonneg.mpr b
  apply le_of_mul_le_mul_left _ p
  rw [mul_add,mul_add,mul_div_cancel₀ _ p.ne']
  linarith only [sq_nonneg (y+L*(1-w)/2),mul_nonneg (sq_nonneg L)
    (mul_nonneg a k),mul_nonneg (sq_nonneg L) k]

theorem recover_test (J : Finset I) (c : Bool) (θ t K : ℝ)
    (u : 0 ≤ m) (p : 0 < L) (s : ℝ) (n r : ℕ) (ω : Ω) (y : I → Point 3 n) :
    let S := liveSet s n ω r y
    let f := xVector s n ω y
    let σ := order (physical s n ω) y
    let A := witnessRate (Fintype.card I) m θ t K
    reading J c m θ t K S σ (xLength s n ω y) f ≤
      protectedTest s n r c m θ t K L (J.image y) ω +
      (A+L) * ind (defect (physical s n ω) y r) +
      (L * width J^6)*strain S (along c ∘ f) := by
  intro S f σ A
  have v := mul_nonneg (mul_nonneg p.le (pow_nonneg (width_pos J).le 6))
    (strain_nn S (along c ∘ f))
  by_cases h : defect (physical s n ω) y r
  · rw [ind_true h,mul_one]
    refine ((le_abs_self _).trans ((reading_valid J c θ t K u).1 S σ _ f)).trans ?_
    have b := recover (y := statistic s n c m θ t K (J.image y) ω) p le_rfl zero_le_one
    have l : 0 ≤ missFit s n r m θ t (J.image y) ω := (ind_mem _).1
    unfold protectedTest A
    dsimp only
    linarith only [b,v,mul_nonneg p.le l]
  rw [ind_false h,mul_zero,add_zero]
  rw [reading_clean (stable_roster h).1]
  obtain ⟨a,b⟩ := keep_range S J m θ t (along c ∘ f)
  refine (recover p a b).trans ?_
  unfold protectedTest
  dsimp only
  rw [missFit_eq h]
  linarith only [mul_le_mul_of_nonneg_left (keep_error S J m θ t (along c ∘ f)) p.le]

omit [DecidableEq I] in
theorem along_strain (S : Finset I) (c : Bool) (f : I → R3) :
    strain S (along c ∘ f) ≤
    2*(strain S (fun i => f i 0) + strain S (fun i => f i 1)) := by
  let F := fun i => f i 0
  let G := fun i => f i 1
  cases c
  · change strain S F ≤ 2*(strain S F + strain S G)
    linarith only [strain_nn S F,strain_nn S G]
  have x : highEntry (along true ∘ f) ≤ 2*(highEntry F+highEntry G) :=
    highEntry_le (mul_nonneg (by norm_num) (add_nonneg (highEntry_nn F) (highEntry_nn G)))
      fun i => (sq_split (F i) (G i)).trans (mul_le_mul_of_nonneg_left
        (add_le_add (entry_le F i) (entry_le G i)) (by norm_num))
  have e : T S (along true ∘ f) = T S F + T S G := sum_add_distrib
  rw [strain,e]
  change _ ≤ 2*(strain S F + strain S G)
  rw [strain,strain]
  linarith only [x,sq_split (T S F) (T S G)]

def allowanceAt (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n r : ℕ) (ω : Ω) :=
  2*(xComponent s n r 0 (strain (I := I)) ω + xComponent s n r 1 (strain (I := I)) ω)

variable (I) in
theorem allowance_dominates (s : ℝ) (n r : ℕ) (c : Bool) (ω : Ω) :
    (batch I (Point 3 n)).E (fun y => strain (liveSet s n ω r y) (along c ∘ xVector s n ω y)) ≤
      allowanceAt I s n r ω := by
  refine (Law.mono _ fun y => along_strain (liveSet s n ω r y) c (xVector s n ω y)).trans ?_
  rw [Law.const_mul,Law.add]
  exact le_rfl

theorem allowance_integral (hs : 0 < s) (n r M : ℕ) :
    Integrable (allowanceAt (Fin M) s n r) (law 3 s) ∧
    (∫ ω, allowanceAt (Fin M) s n r ω ∂law 3 s) =
      4*(markTotal s n r M + highMean s n r M) := by
  have e : incoming s n r (strain (I := Fin M)) =
      totalAt (Fin M) s n r + highAt (Fin M) s n r := by
    funext ω
    simp only [incoming,strain,Law.add]
    rfl
  have p := totalAt_int (Fin M) hs n r
  have q := high_int (Fin M) hs n r
  have i (d : Fin 3) := (component_iso hs d n r (strain (I := Fin M))).integrable_snd
    (e.symm ▸ p.add q)
  refine ⟨((i 0).add (i 1)).const_mul _,?_⟩
  unfold allowanceAt
  rw [integral_const_mul,integral_add (i 0) (i 1),
    ← (component_iso hs 0 n r _).integral_eq,← (component_iso hs 1 n r _).integral_eq,
    e]
  simp only [Pi.add_apply,integral_add p q]
  unfold markTotal highMean
  ring

theorem allowance_nn (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n r : ℕ) (ω : Ω) :
    0 ≤ allowanceAt I s n r ω :=
  le_trans (Law.nonneg_E _ fun _ => strain_nn ..) (allowance_dominates I s n r false ω)

theorem average_integral {X : Type} [Fintype X] (μ : Law X) {G : X → Ω → ℝ}
    (h : ∀ x, Integrable (G x) (law 3 s)) :
    Integrable (fun ω => μ.E (fun x => G x ω)) (law 3 s) ∧
      (∫ ω, μ.E (fun x => G x ω) ∂law 3 s) = μ.E (fun x => ∫ ω, G x ω ∂law 3 s) := by
  unfold Law.E
  refine ⟨integrable_finsetSum _ (fun x _ => (h x).const_mul (μ.mass x)),?_⟩
  rw [integral_finsetSum _ (fun x _ => (h x).const_mul (μ.mass x))]
  simp only [integral_const_mul]

end Coarse
end Marks

end PD3
