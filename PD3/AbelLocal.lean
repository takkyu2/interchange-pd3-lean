module

public import PD3.AbelTest

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Real
namespace Abel

variable {v : ℕ → ℝ} {C K ε η : ℝ}

theorem oscillation (h : regular v) (hp : ∀ j, 0 ≤ v j)
    (hη : 0 < η) (n j : ℕ) :
    |v (n+j) - v n| ≤ η*v n + (1 + 1/η) * v j := by
  let x := √(v n)
  let y := √(v (n+j)) - x
  have a : y^2 ≤ v j := by
    have b := pow_le_pow_left₀ (abs_nonneg _) (h n j) 2
    rwa [sq_sqrt (hp _),sq_abs] at b
  have b : v (n+j) - v n = 2*x*y + y^2 := by
    have q : (y+x)^2 = v (n+j) := by
      unfold y
      rw [sub_add_cancel,sq_sqrt (hp _)]
    have e : x^2 = v n := sq_sqrt (hp n)
    nlinarith
  have d : η * (η*v n + (1+1/η) * v j) = (η*x)^2 + (η+1)*v j := by
    rw [mul_pow,show x^2 = v n from sq_sqrt (hp _)]
    field_simp
  rw [b,← mul_le_mul_iff_right₀ hη,d,← abs_of_pos hη,← abs_mul]
  rw [abs_of_pos hη]
  apply abs_le.mpr
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left a hη.le,sq_nonneg (η*x-y),
    sq_nonneg (η*x+y),sq_nonneg y,hp j]

theorem local_modulus (h : regular v) (hp : ∀ j, 0 ≤ v j)
    (hC : 0 < C) (hv : ∀ j, v j ≤ C * j) (K : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n j : ℕ, (j:ℝ) ≤ 4*δ*n →
      |(v (n+j) - K*((n+j:ℕ):ℝ)) - (v n - K*n)| ≤ ε*n := by
  let η := ε/2/C
  let M := (1+1/η)*C + |K|
  have e : 0 < η := by unfold η; positivity
  have m : 0 < M := by unfold M; positivity
  let δ := ε/8/M
  refine ⟨δ,by unfold δ; positivity,fun n j hj => ?_⟩
  have a : η*C = ε/2 := div_mul_cancel₀ _ hC.ne'
  have b : δ*M = ε/8 := div_mul_cancel₀ _ m.ne'
  push_cast
  rw [show v (n+j) - K*((n:ℝ)+j) - (v n - K*n) = v (n+j) - v n - K*j by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have d := (oscillation h hp e n j).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hv n) e.le)
      (mul_le_mul_of_nonneg_left (hv j) (by positivity : 0 ≤ 1+1/η)))
  have p := mul_le_mul_of_nonneg_left hj m.le
  have q : |v (n+j)-v n| + |K| * j ≤ η*C*n + M*j := by unfold M; linarith
  exact q.trans ((add_le_add le_rfl p).trans_eq (by
    rw [a,show M*(4*δ*n) = 4*(δ*M)*n by ring,b]
    ring))

def cut (d : ℝ) := exp (-(1+d))

theorem cut_anti : StrictAnti cut := fun a b h => exp_lt_exp.mpr (by linarith)

def bump (d : ℝ) (x : ℝ) := max 0 (min (x-cut (4*d)) (cut 0 - x))

theorem bump_cont (d : ℝ) : Continuous (bump d) := by unfold bump; fun_prop

theorem bump_nonneg (d x) : 0 ≤ bump d x := le_max_left ..

theorem cut_pow {n : ℕ} (hn : 0 < n) (j : ℕ) :
    rate n ^ (n+j) = cut ((j:ℝ)/n) := by
  rw [rate_pow,cut,Nat.cast_add,add_div,div_self (by positivity : (n:ℝ) ≠ 0)]

theorem bump_support {n : ℕ} (hn : 0 < n) {d : ℝ} {m : ℕ}
    (a : 0 < bump d (rate n ^ m)) :
    ∃ j, m = n+j ∧ (j:ℝ) ≤ 4*d*n := by
  have b := lt_min_iff.mp ((lt_max_iff.mp a).resolve_left (lt_irrefl _))
  have c : n ≤ m := by
    by_contra! e
    have r := pow_le_pow_of_le_one (rate_mem hn).1.le (rate_mem hn).2.le e.le
    have u := cut_pow hn 0
    simp only [add_zero,Nat.cast_zero,zero_div] at u
    linarith [b.2]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le c
  refine ⟨j,rfl,?_⟩
  rw [cut_pow hn] at b
  apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp
  by_contra! p
  linarith [cut_anti p,b.1]

end Abel

end PD3
