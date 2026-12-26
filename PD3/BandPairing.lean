module

public import PD3.BandStationary
public import PD3.BandAuxScale

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

variable {e u : Bond3} {w : List Bond3} {x y : Loc} {M R : ℕ}

variable {ω : Ω} {h : n ≤ m}

open Real

def excess (s : ℝ) (n R : ℕ) (ω : Ω) :=
  exp (-(R:ℝ)) * ∑ x : Point 3 n, exp (moves n (history s n ω) x.val)

theorem excess_nn (s : ℝ) (n R : ℕ) (ω : Ω) : 0 ≤ excess s n R ω := by
  unfold excess
  positivity

theorem high_step (h : ¬boundedLegs s n R ω) : 1 ≤ excess s n R ω := by
  unfold boundedLegs at h
  push Not at h
  obtain ⟨x,hx,p⟩ := h
  have t := single_le_sum (s := univ)
    (f := fun x : Point 3 n => exp (moves n (history s n ω) x.val))
    (fun x _ => (exp_pos _).le) (mem_univ (⟨x,hx⟩ : Point 3 n))
  apply le_trans _ (mul_le_mul_of_nonneg_left t (exp_pos (-(R:ℝ))).le)
  rw [← exp_add,one_le_exp_iff,add_comm,← sub_eq_add_neg,sub_nonneg]
  exact Nat.cast_le.mpr p.le

theorem excess_mean (hs : 0 < s) (n R : ℕ) :
    Integrable (excess s n R) (law 3 s) ∧
    (∫ ω, excess s n R ω ∂law 3 s) = exp (-(R:ℝ)) * (V n * jumpExp s) := by
  have u := fun (x : Point 3 n) (_ : x ∈ univ) => (move_exp hs x).1
  refine ⟨(integrable_finsetSum _ u).const_mul _,?_⟩
  unfold excess
  rw [integral_const_mul,integral_finsetSum _ u]
  simp only [fun x : Point 3 n => (move_exp hs x).2,sum_const,nsmul_eq_mul,card_univ]
  rw [← vol_eq]; rfl

theorem compare_center (h : n ≤ m) (j : 0 < T) (u : 16*T ≤ side n)
    (z : 2*(T+2*R+M*R) ≤ n) (ω : Ω) :
    centerValue d s m M T ω ^ 2 ≤ centerValue d s n M T ω ^ 2 +
      (T:ℝ)^8 * excess s n R ω + envelope d s m T ω / (T:ℝ)^8 := by
  have y : 16*T ≤ side m := by unfold side at *; omega
  have g := envelope_four d s j y M ω
  have c : 0 < (T:ℝ)^8 := by positivity
  by_cases b : boundedLegs s n R ω
  · have v := (show 0 ≤ centerValue d s m M T ω ^ 4 by positivity).trans g
    rw [center_agree d h b u z]
    exact (le_add_of_nonneg_right (mul_nonneg c.le (excess_nn ..))).trans
      (le_add_of_nonneg_right (div_nonneg v c.le))
  have a := le_mul_of_one_le_right c.le (high_step b)
  have e (x : ℝ) : x^2 ≤ (T:ℝ)^8 + x^4/(T:ℝ)^8 := by
    rw [← sub_le_iff_le_add',le_div_iff₀ c]
    nlinarith only [sq_nonneg (x^2-(T:ℝ)^8),mul_nonneg (sq_nonneg x) c.le]
  exact (e _).trans (add_le_add
    (a.trans (le_add_of_nonneg_left (sq_nonneg _))) (div_le_div_of_nonneg_right g c.le))

theorem compare_mean (hs : 0 < s) (h : n ≤ m) (j : 0 < T) (u : 16*T ≤ side n)
    (z : 2*(T+2*R+M*R) ≤ n) :
    centralMoment d s m M T ≤ centralMoment d s n M T +
      (T:ℝ)^8 * (exp (-(R:ℝ))*(V n * jumpExp s)) +
        ((T:ℝ)^4 * (16*clockMom s 4)) / (T:ℝ)^8 := by
  have y : 16*T ≤ side m := by unfold side at *; omega
  have a : Integrable (fun ω => centerValue d s n M T ω ^ 2) (law 3 s) :=
    point_square_int d hs j u M _
  have e := excess_mean hs n R
  have q := e.1.const_mul ((T:ℝ)^8)
  have c := averaged_four d hs j y
  have f := c.1.div_const ((T:ℝ)^8)
  have v := integral_mono (point_square_int d hs j y M (origin m)) ((a.add q).add f)
    (compare_center d h j u z)
  rw [integral_add' (a.add q) f,integral_add' a q,integral_const_mul,e.2,integral_div] at v
  exact v.trans (add_le_add le_rfl (div_le_div_of_nonneg_right c.2 (by positivity)))


theorem aux_spare (g : 1000 ≤ T) :
    2*(T + 2*T + markCut T*T) ≤ aux 401 T := by
  have r : 1 ≤ T := by omega
  have h : markCut T ≤ T^250 := by exact_mod_cast cut_250 (A := T) (by exact_mod_cast g)
  have z := Nat.mul_le_mul_right T h
  rw [← pow_succ] at z
  change markCut T*T ≤ T^251 at z
  have e := le_self_pow₀ r (show 251 ≠ 0 by decide)
  have b : 16*T^251 ≤ T^401 :=
    (Nat.mul_le_mul_right _ (show 16 ≤ T by omega)).trans
      ((pow_succ' T 251).symm.le.trans (pow_le_pow_right₀ r (by decide)))
  unfold aux
  omega

theorem aux_volume (g : 3 ≤ T) : V (aux 401 T) = (T:ℝ)^1203 := by
  rw [Wind.vol_cube,Wind.sideR,aux_side (by decide) g,Nat.cast_pow,← pow_mul]

theorem aux_exception (s : ℝ) :
    ∀ᶠ T : ℕ in atTop,
      (T:ℝ)^8*(exp (-(T:ℝ)) * (V (aux 401 T) * jumpExp s)) ≤ 1/(T:ℝ) := by
  have u := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1212).comp
    tendsto_natCast_atTop_atTop).mul_const (jumpExp s)
  rw [zero_mul] at u
  filter_upwards [eventually_ge_atTop 3,u.eventually (gt_mem_nhds zero_lt_one)] with T h e
  have z : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  rw [le_div_iff₀ z,aux_volume h]
  exact le_trans (le_of_eq (by ring :
    (T:ℝ)^8*(exp (-(T:ℝ)) * ((T:ℝ)^1203 * jumpExp s)) * T =
      ((T:ℝ)^1212 * exp (-(T:ℝ))) * jumpExp s)) e.le



theorem aux_fourth (s : ℝ) : ∀ᶠ T : ℕ in atTop,
    ((T:ℝ)^4 * (16*clockMom s 4)) / (T:ℝ)^8 ≤ 1/(T:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (16*clockMom s 4))] with T h e
  have j : 1 ≤ (T:ℝ) := by exact_mod_cast h
  have z := zero_lt_one.trans_le j
  rw [div_le_div_iff₀ (by positivity) z,one_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e
    (pow_nonneg z.le 4)) z.le).trans ?_
  rw [← pow_succ,← pow_succ]
  exact pow_le_pow_right₀ j (by decide)



open Wind

theorem clip_decay :
    ∀ᶠ s : ℝ in atTop, ∀ᶠ T : ℕ in atTop, ∀ k : ℕ,
      ((2:ℝ)^k)^800 ≤ T → (T:ℝ) ≤ ((2:ℝ)^k)^801 →
      ∀ n : ℕ, (T:ℝ)^401 ≤ sideR n → ∀ d : Fin 3,
      localBand d s n (markCut T) T ≤ 6*(V n/2^k) := by
  filter_upwards [shorter_aux,eventually_gt_atTop 0] with s p hs
  filter_upwards [p,aux_exception s,aux_fourth s,eventually_ge_atTop 1000] with T f v w g
  intro k x y n h d
  have j : 0 < T := by omega
  have z := (aux_window (by omega : 16 ≤ T)).2.1
  have r : T^401 ≤ side n := by unfold sideR at h; exact_mod_cast h
  have a : aux 401 T ≤ n := by unfold aux; unfold side at r; omega
  have m := f k x y d
  rw [local_center d hs j z] at m
  have t : centralMoment d s (aux 401 T) (markCut T) T ≤ 4*(1/2^k) := by
    apply le_of_mul_le_mul_left _ (V_pos (aux 401 T))
    exact m.trans_eq (by ring)
  have q := (compare_mean d hs a j z (aux_spare g)).trans (add_le_add (add_le_add t v) w)
  rw [local_center d hs j (by unfold side at *; omega)]
  have e : (1:ℝ)/T ≤ 1/2^k := one_div_le_one_div_of_le (by positivity)
    ((le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by decide : 800 ≠ 0)).trans x)
  exact (mul_le_mul_of_nonneg_left (q.trans (add_le_add (add_le_add le_rfl e) e))
    (V_pos n).le).trans_eq (by ring)


end CurrentBand
end Gap

end PD3
