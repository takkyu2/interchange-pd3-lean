module

public import PD3.ScheduleGap
public import PD3.Mass

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)


open Slots
set_option synthInstance.maxSize 512
variable {s d t : ℝ} {n B J k j : ℕ}

def fee (G : Ground (Point 3 n)) (s : ℝ) (m : ℕ) :=
  (G.edges.card:ℝ)*stepSize s m*((bonds 3 n).card*s)

theorem fee_zero (G : Ground (Point 3 n)) (s : ℝ) :
    Tendsto (fee G s) atTop (𝓝 0) := by
  unfold fee
  simpa only [mul_zero,zero_mul] using (((limit_size s).const_mul (G.edges.card:ℝ)).mul_const
    ((bonds 3 n).card*s))

theorem mesh_bounds (G : Ground (Point 3 n)) (hs : 0 < s) (m : ℕ)
    (h : stepSize s m ≤ 1) :
    0 < chance s m ∧ chance s m ≤ stepSize s m ∧
    s/2 ≤ slots s m * chance s m ∧ slots s m * chance s m ≤ s ∧
    meshLoss G (chance s m) (Fintype.card (Indices 3 n s m)) ≤ fee G s m := by
  obtain ⟨l,u⟩ := chance_bounds hs m h
  have a : 0 < (slots s m:ℝ) := Nat.cast_pos.mpr (slots_pos s m)
  have p := (half_pos (div_pos hs a)).trans_le l
  have e : slots s m * stepSize s m = s := mul_div_cancel₀ _ a.ne'
  have v := (mul_le_mul_of_nonneg_left u a.le).trans_eq e
  refine ⟨p,u,?_,v,?_⟩
  · have y := mul_le_mul_of_nonneg_left l a.le
    rwa [← mul_div_assoc,e] at y
  have k : Fintype.card (Indices 3 n s m) = (bonds 3 n).card * slots s m := by
    simp [Indices,Inputs,Gate,slots]
    ring
  rw [meshLoss,k,Nat.cast_mul,mul_assoc ((bonds 3 n).card:ℝ),fee]
  exact mul_le_mul (by gcongr) (by gcongr) (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) (p.le.trans u))

/-- Arbitrary upper length M. The finite schedule is removed at fixed n
before using any large-volume estimate. -/
theorem physical_gap (g : RangeOK B (side n) J) (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/t^104) (cost : Costs B P.n t s d) (hs : 8*P.s.u ≤ s)
    (h : B^P.n ≤ side n) (le : j ≤ J) (r : 4*reach B (B^P.n) j < side n)
    {a : ℕ} (m : boxSize B P.n j ≤ a) (M : ℕ) :
    torusTail 3 s a n - torusTail 3 s M n ≤
      price (Point 3 n) B P.n J j s d t + pinNumber B P.n J j P.a * M / V n := by
  let G := ground 3 n (by decide)
  let Z := chart 3 n (by decide)
  have fit := Z.fits g (by decide) (by decide) P room (P.radius ▸ h)
  have law' (t : ℕ) := mesh_fraction s n t id (C := 1) (fun r hr =>
    (abs_of_nonneg hr.1).trans_le hr.2)
  have l := (law' M).sub (law' a)
  simp only [id_eq,mean_fraction,sub_sub_sub_cancel_left] at l
  have upper := ((fee_zero G s).const_add (price (Point 3 n) B P.n J j s d t)).add_const
    (pinNumber B P.n J j P.a * M / V n)
  rw [add_zero] at upper
  apply le_of_tendsto_of_tendsto l upper
  have sp : 0 < s := by linarith [P.s.up]
  filter_upwards [pace_exists (bonds 3 n) G P.s P.a hs,
    (limit_size s).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/128)),
    (limit_size s).eventually (ge_mem_nhds cost.2.1)] with z hz hq hd
  obtain ⟨pace,time,small⟩ := hz
  change stepSize s z ≤ 1/128 at hq
  change stepSize s z ≤ d at hd
  obtain ⟨qp,qu,sl,su,fee'⟩ := mesh_bounds G sp z (by linarith)
  let C := clockSchedule 3 n s z (by decide)
  let p := prior s (bonds 3 n) (bin z)
  have hp : (C.circuit.deck p).OnePoint P.a (Sparse G B 2) :=
    pace.onePoint fit (clock_windows 3 n s z (by decide) rfl time) small
  have o : C.order.map C.edge = copies (slots s z) ((sweep (bonds 3 n)).map bond) :=
    const_order _ _ _ bond
  obtain ⟨L,ln,ls,lo⟩ := copies.chunks _ _ o
  have e (i) : C.edge i ∈ G.edges :=
    mem_image.mpr ⟨i.2.1,mem_univ _,rfl⟩
  have ll (l) (hl : l ∈ L) : G.Sweep C.edge l := by
    unfold Ground.Sweep
    rw [ls l hl]
    exact cycle_edges _ _
  rw [← ln] at sl su
  have result := schedule_gap C p Z g P room dt cost h le r e L ll lo.symm
    (equal_rate sp _ _) qp (qu.trans hq) (qu.trans hd) su sl hp m M
  rw [vol_eq] at result
  exact result.trans (add_le_add (add_le_add le_rfl fee') le_rfl)

end Gap

end PD3
