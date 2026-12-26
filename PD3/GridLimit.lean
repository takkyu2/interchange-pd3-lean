module

public import PD3.Dyadic

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

theorem place_next (n : ℕ) (t : ℝ) : place (n+1) t = 2 * place n t ∨
    place (n+1) t = 2 * place n t + 1 := by
  have h : place (n+1) t < 2 * place n t + 2 := by
    apply (Nat.floor_lt' (by omega)).mpr
    push_cast
    rw [pow_succ]
    unfold place
    linarith [Nat.lt_floor_add_one (t * 2^n)]
  have b : 2 * place n t ≤ place (n+1) t := by
    by_cases ht : 0 ≤ t
    · apply Nat.le_floor
      push_cast
      rw [pow_succ]
      unfold place
      linarith [Nat.floor_le (by positivity : 0 ≤ t * 2^n)]
    have c : place n t = 0 := Nat.floor_eq_zero.mpr
      ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht) (by positivity)).trans_lt zero_lt_one)
    simp [c]
  omega

theorem place_lt {m : ℕ} {t : ℝ} (hm : 0 < m) (ht : t < m) (n : ℕ) :
    place n t < m*2^n := by
  apply (Nat.floor_lt' (by positivity)).mpr
  push_cast
  gcongr

theorem mesh_double (n i : ℕ) : meshTime (n+1) (2*i) = meshTime n i := by
  apply NNReal.eq
  rw [mesh_real,mesh_real,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
  field_simp

def GridBound (m n : ℕ) (w : Raw) : Prop :=
  ∀ j < m*2^n, dist (w (meshTime n j)) (w (meshTime n (j+1))) ≤ ratio^n

theorem stair_step {m n : ℕ} {w : Raw} {t : ℝ} (hm : 0 < m)
    (ht : t < m) (h : GridBound m (n+1) w) :
    dist (stair n w t) (stair (n+1) w t) ≤ ratio^(n+1) := by
  unfold stair
  rw [← mesh_double n]
  rcases place_next n t with e | e
  · rw [e,dist_self]
    exact pow_nonneg ratio_pos.le _
  rw [e]
  apply h
  have := place_lt hm ht (n+1)
  omega

theorem stair_approx {m n : ℕ} {w : Raw} {t : ℝ} (hm : 0 < m)
    (ht : t < m) (h : ∀ k ≥ n, GridBound m k w) :
    Tendsto (fun k => stair k w t) atTop (𝓝 (dyadicLimit w t)) ∧
    dist (stair n w t) (dyadicLimit w t) ≤ ratio^(n+1) / (1-ratio) := by
  let f := fun k => stair (k+n) w t
  have a (k) : dist (f k) (f (k+1)) ≤ ratio^(n+1)*ratio^k := by
    dsimp [f]
    rw [← pow_add,show k+1+n = k+n+1 by omega,show n+1+k = k+n+1 by omega]
    exact stair_step hm ht (h _ (by omega))
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric ratio _
    ratio_lt a)
  have b := (tendsto_add_atTop_iff_nat (f := fun k => stair k w t) n).mp hv
  rw [dyadicLimit, b.limUnder_eq]
  exact ⟨b,by simpa [f] using dist_le_of_le_geometric_of_tendsto₀ ratio _ ratio_lt a hv⟩

theorem place_close {x y : ℝ} {n : ℕ} (h : dist x y < 1/2^n) :
    place n x ≤ place n y + 1 := by
  suffices place n x < place n y + 2 by omega
  refine (Nat.floor_lt' (by omega)).mpr ?_
  rw [Real.dist_eq,abs_lt] at h
  have a := (lt_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mp h.2
  push_cast
  unfold place
  linarith [Nat.lt_floor_add_one (y * 2^n)]

theorem stair_close {m n : ℕ} {w : Raw} {x y : ℝ} (hm : 0 < m)
    (hx : x < m) (hy : y < m) (h : GridBound m n w) (hxy : dist x y < 1/2^n) :
    dist (stair n w x) (stair n w y) ≤ ratio^n := by
  have a := place_close hxy
  have b := place_close (by rw [dist_comm]; exact hxy : dist y x < 1/2^n)
  have c : place n x = place n y ∨ place n x = place n y + 1 ∨
      place n y = place n x + 1 := by omega
  unfold stair
  rcases c with e | e | e
  · rw [e,dist_self]
    exact pow_nonneg ratio_pos.le _
  · rw [e,dist_comm]
    exact h _ (place_lt hm hy n)
  rw [e]
  exact h _ (place_lt hm hx n)

theorem GridRegular.tendsto {w : Raw} (h : GridRegular w) (x : ℝ) :
    Tendsto (fun n => stair n w x) atTop (𝓝 (dyadicLimit w x)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max x 0)
  obtain ⟨n,hn⟩ := eventually_atTop.1 (h m)
  exact (stair_approx (n := n) (by exact_mod_cast (max_lt_iff.mp hm).2)
    (max_lt_iff.mp hm).1 hn).1

theorem GridRegular.continuous {w : Raw} (h : GridRegular w) :
    Continuous (dyadicLimit w) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨m,hm⟩ := exists_nat_gt (max (x+1) 0)
  have hm' : 0 < m := by exact_mod_cast (max_lt_iff.mp hm).2
  obtain ⟨r,hr⟩ := eventually_atTop.1 (h m)
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one ratio_pos.le ratio_lt
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop r).and
    (lim.eventually (gt_mem_nhds (show (0:ℝ) < ε/20 by positivity)))).exists
  refine ⟨min 1 (1/2^n),by positivity,?_⟩
  intro y hy
  obtain ⟨hy1,hy2⟩ := lt_min_iff.mp hy
  have hx : x < m := by linarith [(max_lt_iff.mp hm).1]
  have hym : y < m := by
    rw [Real.dist_eq,abs_lt] at hy1
    linarith [(max_lt_iff.mp hm).1]
  have a := (stair_approx hm' hx (n := n) (fun k hk => hr k (hn.trans hk))).2
  have b := (stair_approx hm' hym (n := n) (fun k hk => hr k (hn.trans hk))).2
  have c := stair_close hm' hym hx (hr n hn) hy2
  have d := dist_triangle4 (dyadicLimit w y) (stair n w y) (stair n w x) (dyadicLimit w x)
  rw [dist_comm (dyadicLimit w y) (stair n w y)] at d
  rw [pow_succ] at a b
  change ratio^n < ε/20 at he
  unfold ratio at *
  norm_num at a b
  linarith

end PD3
