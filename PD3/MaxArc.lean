module

public import PD3.Peak
public import PD3.Paths

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace TraceArc
variable {s a ε : ℝ} {n h r t : ℕ} {ω : Ω}

def lastTime (n : ℕ) (π : Loc → Loc) (x : Loc) :=
  (orbitIn (sites 3 n) π x).card

theorem included (j : ℕ) : (range (j+1)).Nonempty :=
  ⟨0,mem_range.mpr (Nat.succ_pos _)⟩

def maximum (s : ℝ) (n : ℕ) (d : Fin 3) (ω : Ω) : ℝ :=
  (sites 3 n).sup' (sites_nonempty n) fun x =>
    (range (lastTime n (box s n ω) x+1)).sup' (included _) fun i => |(S s n ω x i d:ℝ)|

theorem max_meas (s : ℝ) (n : ℕ) (d : Fin 3) : Measurable (maximum s n d) :=
  measurable_obs s n fun _ π g =>
    (sites 3 n).sup' (sites_nonempty n) fun x =>
      (range (lastTime n π x+1)).sup' (included _) fun i =>
        |(((∑ k ∈ range i, g (π^[k] x)) d:ℤ):ℝ)|

theorem max_eq (s : ℝ) (n : ℕ) (d : Fin 3) (ω : Ω) :
    ∃ x ∈ sites 3 n, ∃ t ≤ lastTime n (box s n ω) x,
      maximum s n d ω = |(S s n ω x t d:ℝ)| := by
  unfold maximum
  obtain ⟨x,h,e⟩ := exists_mem_eq_sup' (sites_nonempty n) (fun x =>
    (range (lastTime n (box s n ω) x+1)).sup' (included _) (fun i => |(S s n ω x i d:ℝ)|))
  obtain ⟨i,b,t⟩ := exists_mem_eq_sup' (included (lastTime n (box s n ω) x))
    (fun i => |(S s n ω x i d:ℝ)|)
  exact ⟨x,h,i,Nat.le_of_lt_succ (mem_range.mp b),e.trans t⟩

theorem le_maximum (s : ℝ) (n : ℕ) (d : Fin 3) (ω : Ω) {x : Loc} (hx : x ∈ sites 3 n)
    {t : ℕ} (b : t ≤ lastTime n (box s n ω) x) : |(S s n ω x t d:ℝ)| ≤ maximum s n d ω :=
  (le_sup' (fun i => |(S s n ω x i d:ℝ)|) (mem_range.mpr (Nat.lt_succ_of_le b))).trans
    (le_sup' (fun x => (range (lastTime n (box s n ω) x+1)).sup' (included _)
      fun i => |(S s n ω x i d:ℝ)|) hx)

theorem max_bounds (s : ℝ) (n : ℕ) (d : Fin 3) (ω : Ω) :
    0 ≤ maximum s n d ω / V n ∧ maximum s n d ω / V n ≤ peak s n d ω := by
  obtain ⟨x,h,i,b,e⟩ := max_eq s n d ω
  rw [e]
  refine ⟨div_nonneg (abs_nonneg _) (V_pos n).le,(div_le_iff₀' (V_pos n)).mpr ?_⟩
  exact (S_bound h i d).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (b.trans ((card_le_card (filter_subset ..)).trans_eq (size_eq n)))) (peak_nonneg ..))

theorem max_int (hs : 0 < s) (n : ℕ) (d : Fin 3) (k : ℕ) :
    Integrable (fun ω => (maximum s n d ω / V n)^k) (law 3 s) := by
  refine (peak_moment hs n d k).1.mono'
    (((max_meas s n d).div_const _).pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  obtain ⟨p,b⟩ := max_bounds s n d ω
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg p _)]
  exact pow_le_pow_left₀ p b _

theorem interpolate (s : ℝ) (n : ℕ) (d : Fin 3) (ω : Ω) {i : ℕ} {x : Loc}
    (h : x ∈ cycleAt s n ω i) (u : unitInterval) :
    |pathAt s n ω i x u d| ≤ maximum s n d ω / Real.sqrt (V n) := by
  obtain ⟨y,e⟩ := cycleAt_orbit h
  let j := lengthAt s n ω i
  have t : lastTime n (box s n ω) x = j := by rw [lastTime,e]; rfl
  have a := u.property.1
  have b := u.property.2
  have v := V_pos n
  by_cases p : (u:ℝ) = 1
  · have u₁ : u = 1 := Subtype.ext p
    rw [u₁,path_end h,← e,← endpoint_lift s n ω y,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (le_maximum s n d ω y le_rfl) (by positivity)
  have jp : 0 < j := card_pos.mpr ⟨_,h⟩
  let z := (u:ℝ)*j
  let k := ⌊z⌋₊
  have l : (k:ℝ) ≤ z := Nat.floor_le (by unfold z; positivity)
  have r : z ≤ (k:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have f : k < j := Nat.cast_lt.mp (l.trans_lt
    (mul_lt_of_lt_one_left (by positivity : 0 < (j:ℝ)) (lt_of_le_of_ne b p)))
  have k₁ := le_maximum s n d ω y (t.symm ▸ f.le : k ≤ lastTime n (box s n ω) x)
  have k₂ := le_maximum s n d ω y (t.symm ▸ f : k+1 ≤ lastTime n (box s n ω) x)
  rw [path_interp s n ω i x u d k f l r,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have eq : (S s n ω x (k+1) d:ℝ) =
      (S s n ω x k d:ℝ) + (lift s n ω ((box s n ω)^[k] x) d:ℝ) := by
    simp [S,sum_range_succ]
  rw [eq] at k₂
  change |(S s n ω x k d:ℝ) + (z-k)*_| ≤ _
  have g := sub_nonneg.mpr l
  have m : 0 ≤ 1-(z-k) := by linarith only [r]
  rw [abs_le] at k₁ k₂ ⊢
  constructor
  · linarith only [mul_le_mul_of_nonneg_left k₁.1 m,mul_le_mul_of_nonneg_left k₂.1 g]
  linarith only [mul_le_mul_of_nonneg_left k₁.2 m,mul_le_mul_of_nonneg_left k₂.2 g]

end TraceArc

end PD3
