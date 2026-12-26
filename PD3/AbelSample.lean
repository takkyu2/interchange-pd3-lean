module

public import PD3.AbelConverse

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Real
namespace Abel

def mesh (n : ℕ) : ℝ := 1-1/(n:ℝ)

def index (r : ℝ) := ⌊1/(1-r)⌋₊

theorem mesh_mem {n : ℕ} (hn : 1 < n) : mesh n ∈ Set.Ioo 0 1 := by
  have a : (1:ℝ) < n := by exact_mod_cast hn
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity : (0:ℝ)<n)).mpr a),
    sub_lt_self _ (by positivity)⟩

theorem mesh_limit : Tendsto mesh atTop (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,(eventually_gt_atTop 1).mono fun _ hn => (mesh_mem hn).2⟩
  unfold mesh
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem scale_limit : Tendsto (fun r : ℝ => 1/(1-r)) (𝓝[<] 1) atTop := by
  have a : Tendsto (fun r : ℝ => 1-r) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub below,ev.mono fun _ hr => sub_pos.mpr hr.2⟩
  simpa only [one_div,comp_def] using tendsto_inv_nhdsGT_zero.comp a

theorem index_limit : Tendsto index (𝓝[<] 1) atTop :=
  tendsto_nat_floor_atTop.comp scale_limit

theorem factor_limit : Tendsto (fun r => (1-r)*index r) (𝓝[<] 1) (𝓝 1) := by
  have e := tendsto_nat_floor_div_atTop.comp scale_limit
  simpa only [comp_def,div_one,div_div_eq_mul_div,mul_comm,index] using e

theorem bracket {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (hn : 1 < index r) :
    mesh (index r) ≤ r ∧ r ≤ mesh (index r+1) := by
  have p : (0:ℝ) < index r := by exact_mod_cast (show 0 < index r by omega)
  have a : 0 < 1-r := sub_pos.mpr hr.2
  have b : (index r:ℝ) ≤ 1/(1-r) := Nat.floor_le (by positivity)
  have c : 1/(1-r) < index r+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ a] at b
  rw [div_lt_iff₀ a] at c
  unfold mesh
  rw [sub_le_comm,le_div_iff₀ p,le_sub_comm,Nat.cast_add,Nat.cast_one,div_le_iff₀ (by positivity)]
  constructor <;> linarith

variable {v : ℕ → ℝ} {r K : ℝ}

theorem mesh_scale (v : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (r : ℝ) :
    ((1-r)*n)^2 * abel v (mesh n) = (1-r)^2 * ∑' j, v j * mesh n ^ j := by
  unfold abel
  rw [show 1-mesh n = 1/n by unfold mesh; ring]
  field_simp

theorem extend (h : regular v) (h0 : v 0 = 0) (hp : ∀ j, 0 ≤ v j)
    (t : Tendsto (fun n => abel v (mesh n)) atTop (𝓝 K)) :
    Tendsto (abel v) (𝓝[<] 1) (𝓝 K) := by
  have l := (factor_limit.pow 2).mul (t.comp index_limit)
  have a : Tendsto (fun r => (1-r)*((index r+1:ℕ):ℝ)) (𝓝[<] 1) (𝓝 1) := by
    have b := factor_limit.add ((tendsto_const_nhds (x := (1:ℝ))).sub below)
    simpa only [Nat.cast_add,Nat.cast_one,mul_add,mul_one,sub_self,add_zero] using b
  have u := (a.pow 2).mul (t.comp ((tendsto_add_atTop_nat 1).comp index_limit))
  rw [one_pow,one_mul] at l u
  have ev' := ev.and (index_limit.eventually (eventually_gt_atTop 1))
  have m {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) (le : x ≤ y) :
      (∑' j, v j * x^j) ≤ ∑' j, v j * y^j :=
    (series h h0 hp hx).tsum_le_tsum (fun j =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le le _) (hp j)) (series h h0 hp hy)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards [ev'] with r hr
    simp only [comp_apply,mesh_scale v (show 0 < index r by have := hr.2; omega)]
    exact mul_le_mul_of_nonneg_left (m (mesh_mem hr.2) hr.1 (bracket hr.1 hr.2).1) (sq_nonneg _)
  filter_upwards [ev'] with r hr
  simp only [comp_apply,mesh_scale v (Nat.succ_pos (index r))]
  exact mul_le_mul_of_nonneg_left
    (m hr.1 (mesh_mem (by have := hr.2; omega)) (bracket hr.1 hr.2).2) (sq_nonneg _)

/-- Geometric-average normalization for the lattice second moment at mean time n (l = j + 1). -/
def geometric (v : ℕ → ℝ) (n : ℕ) :=
  (1/(n:ℝ))^2 * ∑' j, v (j+1) * mesh n ^ j

theorem shift_geometric (h : regular v) (h0 : v 0 = 0) (hp : ∀ j, 0 ≤ v j)
    {n : ℕ} (hn : 1 < n) :
    abel v (mesh n) = geometric v n * mesh n := by
  rw [abel,(series h h0 hp (mesh_mem hn)).tsum_eq_zero_add,h0,zero_mul,zero_add,
    show 1-mesh n = 1/n by unfold mesh; ring,geometric,mul_assoc,← tsum_mul_right]
  congr 1
  exact tsum_congr fun j => by rw [pow_succ,mul_assoc]

theorem geometric_iff (h : regular v) (h0 : v 0 = 0) (hp : ∀ j, 0 ≤ v j) :
    Tendsto (geometric v) atTop (𝓝 K) ↔ Tendsto (fun j => v j/j) atTop (𝓝 K) := by
  have q := tendsto_nhdsWithin_iff.mp mesh_limit |>.1
  constructor
  · intro t
    have a := t.mul q
    rw [mul_one] at a
    exact recover h h0 hp (extend h h0 hp (a.congr' ((eventually_gt_atTop 1).mono
      fun _ hn => (shift_geometric h h0 hp hn).symm)))
  intro t
  have a := ((converse t).comp mesh_limit).div q one_ne_zero
  rw [div_one] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [Pi.div_apply,comp_apply,shift_geometric h h0 hp hn,mul_div_cancel_right₀ _ (mesh_mem hn).1.ne']

end Abel

end PD3
