module

public import PD3.RewindMesh
public import PD3.ResolSweep
public import PD3.ResolAxis
public import PD3.ActualScatter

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

/-- One-period signed crossings at the positively oriented bond based at y. -/
def visits (n : ℕ) (d : Fin 3) (y : Loc) : List Bond3 → Loc → ℝ
  | [], _ => 0
  | e::w,x => (PD3.jump n e x d:ℝ) * ind (e.1 = y) +
       visits n d y w (Equiv.swap e.1 (endpoint n e) x)

theorem visits_bound (n : ℕ) (x y : Loc) (w : List Bond3) :
    |visits n d y w x| ≤ w.length := by
  induction w generalizing x with
  | nil => simp [visits]
  | cons e w ih =>
    have k : |(PD3.jump n e x d:ℝ)| ≤ 1 := by
      simp only [PD3.jump,Pi.sub_apply]
      by_cases b : d = e.2 <;> split_ifs <;> norm_num [step,b]
    rw [visits,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm (w.length:ℝ)]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (ind_mem _).1]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (ind_mem _).2).trans k) (ih _)

def countRow (w : Indices 3 n s m → Bool) (y : Point 3 n)
    (z : Indices 3 n s m × Point 3 n) :=
  row (table n s m).circuit.wiring (chargeAt n s m d) w z * ind (z.1.2.1.val.1 = y.val)

theorem read_visits (w : Indices 3 n s m → Bool)
    (l : List (Indices 3 n s m)) (x y : Point 3 n) :
    readLeg (table n s m) w (countRow d w y) l x =
      visits n d y.val ((l.filter w).map (fun i => i.2.1.val)) x.val := by
  let C := (table n s m).circuit
  induction l generalizing x with
  | nil => simp [readLeg,visits]
  | cons i l ih =>
    rw [readLeg,ih]
    have h : C.edge i = bond i.2.1 := rfl
    change chargeAt _ _ _ _ (i,x) (C.next i,C.action w i x) * ind (i.2.1.val.1 = y.val) +
      visits n _ _ _ (C.action w i x).val = _
    cases e : w i
    · simp [Circuit.action,e,chargeAt,GateCharge.spatial,GateCharge.weight,GateCharge.signed]
    simp only [Circuit.action,e,↓reduceIte,h,spatial_swap,List.filter_cons_of_pos,
      List.map_cons,visits]
    exact congrArg (· * ind (i.2.1.val.1 = y.val) + _) (active_jump d i x)

theorem block_visits (w : Indices 3 n s m → Bool) (x y : Point 3 n) :
    PeriodFlow.block (table n s m) w (countRow d w y) x =
      visits n d y.val (concatenate s (approx s (bonds 3 n) m w)) x.val := by
  rw [block_list,read_visits,serial_read]
  rfl


def perWord (P : Finset (Point 3 n)) (w : List Bond3) (y : Point 3 n) :=
  ∑ x ∈ dead (restrictBox n (Period.transact (endpoint n) w)) P, visits n d y.val w x.val

def field (s : ℝ) (P : Finset (Point 3 n)) (ω : Ω) (y : Point 3 n) :=
  ∑ x ∈ dead (physical s n ω) P, visits n d y.val (history s n ω) x.val

theorem perWord_history (P : Finset (Point 3 n)) (ω : Ω) :
    perWord d P (history s n ω) = field d s P ω := by
  funext y
  unfold field physical perWord
  rw [box_word]

theorem field_sample (A B : Finset (Point 3 n)) (x : Point 3 n)
    (w : Indices 3 n s m → Bool) :
    perWord d (insert x A) (concatenate s (approx s (bonds 3 n) m w)) =
      (Rewind.board A B x w).current (direction d) := by
  funext y
  rw [perWord,restriction (σ := turn (table n s m) w)
    (f := Period.transact (endpoint n) (concatenate s (approx s (bonds 3 n) m w)))
    (enact 3 n s m (by decide) w)]
  simp_rw [← block_visits d w _ y]
  rw [← dead_sum (table n s m) w]
  unfold Probe.current
  refine sum_congr rfl fun z _ => ?_
  have e : z.1.2.1.val.1 = y.val ↔ (bond z.1.2.1).x = y :=
    ⟨fun h => Subtype.ext h,congrArg Subtype.val⟩
  rw [countRow,e]
  rfl



theorem word_cap (P : Finset (Point 3 n)) (w : List Bond3) (y : Point 3 n) :
    |perWord d P w y| ≤ vol (Point 3 n) * w.length := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (w.length:ℝ)
    (fun x _ => visits_bound d n x.val y.val w)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)

theorem band_cap (P : Finset (Point 3 n)) (w : List Bond3) (j : 0 < T) :
    |Tent.band (tor n) (perWord d P w) T| ≤
      (vol (Point 3 n))^5 * (w.length:ℝ)^2 := by
  let V' := vol (Point 3 n)
  have u (x : Point 3 n) :
      |∑ y, perWord d P w y * Tent.weight (tor n) T x y| ≤ V' * (V' * w.length) := by
    apply (abs_sum_le_sum_abs ..).trans
    refine (sum_le_card_nsmul _ _ (V'*w.length) (fun y _ => ?_)).trans_eq ?_
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Probe.tent_unit _ j x y)).trans
        (word_cap d P w y)
    rw [nsmul_eq_mul,card_univ]
    rfl
  rw [abs_of_nonneg (Tent.band_nonneg ..)]
  refine (sum_le_card_nsmul _ _ ((V' * (V' * w.length))^2) (fun x _ => ?_)).trans_eq ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (u _) _
  rw [nsmul_eq_mul,card_univ]
  unfold V' vol
  ring


end CurrentBand
end Gap

end PD3
