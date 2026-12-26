module

public import PD3.PathRead

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks Marks Gap Gap.Wind VectorOrder
variable {s η K : ℝ} {n r k m j : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {ρ σ : Equiv.Perm I} {S : Finset I}
  {a : Fin k → I} {y : I → Point 3 n}

open Equiv
variable {i : I} {u v : unitInterval} {b : I → R3}

open TraceArc PD3.Dyadic
variable {G M H : ℕ}

variable {L Q ε : ℝ} {R : ℕ → ℕ}


open Separation
variable {F : Reader k}


def toll (k : ℕ) (I : Type) [Fintype I] (n M G : ℕ) :=
  timing I n M (k * ((G+2:ℝ)*noise (Fintype.card I)))

omit [DecidableEq I] in
theorem timing_nn {x : ℝ} (h : 0 ≤ x) : 0 ≤ timing I n M x := by
  have a : 0 ≤ vol I := Nat.cast_nonneg _
  have b := V_pos n
  unfold timing; positivity

theorem toll_mean [Nonempty I] (s : ℝ) (n k M G : ℕ) (ω : Ω) :
    (batch I (Point 3 n)).E (fun y => timing I n M (clocks s n k M G ω y)) ≤
      toll k I n M G := by
  simp only [toll,timing,Law.add,Law.const,Law.const_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (clocks_avg s n k M G ω) le_rfl) (by norm_num)) le_rfl) le_rfl

theorem full_bound (f : Light F) (s : ℝ) (ω : Ω) (r : ℕ) (y : I → Point 3 n) :
    |filled s n k (read F) ω y - view s n r (display F) ω y| ≤ 2 :=
  (abs_sub ..).trans ((add_le_add (filled_bound zero_le_one (read_bound f) s n ω y)
    (display_small f ..)).trans_eq (by norm_num))

theorem time_fine {x : ℝ} (q : 0 < Q) (w : V n / Q < H+1) (h : 0 < H)
    (e : ¬x ≤ H / V n) : 2 ≤ 4*Q*x := by
  have a : (1:ℝ) ≤ H := by exact_mod_cast h
  have b := (div_lt_iff₀ q).mp w
  have c := (div_lt_iff₀ (V_pos n)).mp (lt_of_not_ge e)
  apply le_of_mul_le_mul_right _ (V_pos n)
  linarith only [b,mul_le_mul_of_nonneg_right a q.le,mul_lt_mul_of_pos_left c q]

theorem point_price [Nonempty I] (d : 0 < η) (t : (r:ℝ) / V n ≤ η)
    (h : volumeN n ≤ G*M) (p : 0 < M) (hH : 0 < H) (q : 0 < Q)
    (w : V n / Q < H+1) (c : 0 ≤ L) (f : Light F) (g : Stable F L) (ω : Ω) :
    |conditional s n k (read F) ω - xRead s n r (display (I := I) F) ω| ≤
      2 * crowd s k η n ω + (L + 2 / min 1 η) * Marks.budget I s n r ω +
        (L*swing s n H ω + 4*Q*toll k I n M G) := by
  let u (y : I → Point 3 n) := L*swing s n H ω + 4*Q*timing I n M (clocks s n k M G ω y)
  let v (y : I → Point 3 n) := filled s n k (read F) ω y - view s n r (display F) ω y
  have a := mul_nonneg c (swing_nn s n H ω)
  have b : 0 ≤ 4*Q := by positivity
  have m (y : I → Point 3 n) : 0 ≤ u y :=
    add_nonneg a (mul_nonneg b (timing_nn clocks_nn))
  have l (y : I → Point 3 n) (z : resolved s n r k η ω y) :
      |v y| ≤ L*samplingError s n r ω y + u y := by
    by_cases e : timing I n M (clocks s n k M G ω y) ≤ H/V n
    · exact (display_true z h p hH e c g).trans
        (add_le_add le_rfl (le_add_of_nonneg_right (mul_nonneg b (timing_nn clocks_nn))))
    exact (full_bound f s ω r y).trans ((time_fine q w hH e).trans
      ((le_add_of_nonneg_left a).trans (le_add_of_nonneg_left (mul_nonneg c sampling_nn))))
  have j := resolve_point (g := fun _ => v) (w := fun _ => u) (ω := ω) d t c
    (full_bound f s ω r) m l
  have e : drawMean I n (fun _ => v) ω =
      conditional s n k (read F) ω - xRead s n r (display (I := I) F) ω := by
    rw [drawMean]; unfold v; rw [Law.sub,← filled_mean (I := I)]; rfl
  rw [e] at j
  refine j.trans (add_le_add le_rfl ?_)
  simp only [drawMean,u,Law.add,Law.const,Law.const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (toll_mean s n k M G ω) b)


theorem path_price [Nonempty I] (hs : 0 < s) (d : 0 < η) (t : (r:ℝ) / V n ≤ η)
    (h : volumeN n ≤ G*M) (p : 0 < M) (hH : 0 < H) (q : 0 < Q)
    (w : V n / Q < H+1) (c : 0 ≤ L) (f : Light F) (g : Stable F L) :
    |testAt s n k (read F) - avg s n r (display (I := I) F)| ≤
      2 * (∫ ω, crowd s k η n ω ∂law 3 s) +
      (L + 2 / min 1 η) * (∫ ω, Marks.budget I s n r ω ∂law 3 s) +
      (L*(∫ ω, swing s n H ω ∂law 3 s) + 4*Q*toll k I n M G) := by
  have x := read_int f s n
  have y := xRead_int (display_small (I := I) f) s n r
  have a := (crowd_int s k η n).const_mul 2
  have b := (budget_formula I s n r).1.const_mul (L + 2 / min 1 η)
  have e := (swing_int hs n H).const_mul L
  have m := integrable_const (μ := law 3 s) (4*Q*toll k I n M G)
  have z := integral_mono (x.sub y).abs ((a.add b).add (e.add m))
    (fun ω => point_price d t h p hH q w c f g ω)
  rw [integral_add' (a.add b) (e.add m),integral_add' a b,integral_add' e m] at z
  simp only [Pi.sub_apply,integral_const,probReal_univ,one_smul,integral_const_mul] at z
  rw [testAt,avg,← integral_sub x y]
  exact (abs_integral_le_integral_abs ..).trans z


end ArcRoot

end PD3
