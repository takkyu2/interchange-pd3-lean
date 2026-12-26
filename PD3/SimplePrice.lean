module

public import PD3.ArcReadout
public import PD3.FirstPower

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Pulse MarkedCurrent
namespace TraceArc
variable {s a ε : ℝ} {n h r t : ℕ} {ω : Ω}

def exception (s : ℝ) (n : ℕ) (a : ℝ) (k : ℕ) :=
  k.factorial * (V n * expBound s) / a^k

theorem cycle_price (hs : 0 < s) (p : 1 ≤ a) (b : 2*a < side n)
    (hp : 0 < (h:ℝ)) (k : ℕ) :
    (spatialLaw s n).prob (fun π => LargeCycle π (decode n a) (3*h)) ≤
      (V n / h)^2 * ((∫ ω, Phi s n ω ∂law 3 s) / V n) + exception s n a k := by
  have a₁ : 0 < a := by linarith
  let I := fun π => ind (LargeCycle π (decode n a) (3*h))
  have v := V_pos n
  have z (ω : Ω) :
      I (physical s n ω) ≤ V n * Phi s n ω / (h:ℝ)^2 + peak s n 0 ω ^ k / a^k := by
    by_cases y : peak s n 0 ω ≤ a
    · apply le_add_of_le_of_nonneg _ (div_nonneg (pow_nonneg (peak_nonneg ..) _) (by positivity))
      by_cases c : LargeCycle (physical s n ω) (decode n a) (3*h)
      · rw [show I (physical s n ω) = 1 from ind_true c,one_le_div (by positivity)]
        exact large_cycle p b y c
      rw [show I (physical s n ω) = 0 from ind_false c]
      exact div_nonneg (mul_nonneg v.le (Phi_nonneg ..)) (sq_nonneg _)
    refine le_add_of_nonneg_of_le (div_nonneg (mul_nonneg v.le (Phi_nonneg ..))
      (sq_nonneg _)) ((ind_mem _).2.trans ((one_le_div (by positivity : 0 < a^k)).mpr ?_))
    exact pow_le_pow_left₀ a₁.le (le_of_not_ge y) _
  obtain ⟨u,e⟩ := peak_moment hs n 0 k
  have w := ((Phi_integrable hs n).const_mul (V n)).div_const ((h:ℝ)^2)
  have j := integral_mono (state_integrable s n I) (w.add (u.div_const _)) z
  simp only [Pi.add_apply] at j
  rw [integral_add w (u.div_const _),integral_div,integral_const_mul,integral_div] at j
  rw [Law.prob,spatial_E]
  refine j.trans (add_le_add (le_of_eq ?_) (div_le_div_of_nonneg_right e (by positivity)))
  field_simp

theorem max_price (hs : 0 < s) (p : 1 ≤ a) (b : 2*a < side n)
    (k : ℕ) (h : ℕ) :
    (∫ ω, maximum s n 0 ω / V n ∂law 3 s) ≤
      (8*h*a / V n + a * (spatialLaw s n).prob (fun π => Big π (decode n a) (8*h))) +
        exception s n a (1+k) * a := by
  have v := V_pos n
  have a₁ : 0 < a := by linarith
  let I := fun π => ind (Big π (decode n a) (8*h))
  have z (ω : Ω) : maximum s n 0 ω / V n ≤
      8*h*a/V n + a*I (physical s n ω) + peak s n 0 ω ^ (1+k)/a^k := by
    have d : 0 ≤ a * I (physical s n ω) := mul_nonneg a₁.le (ind_mem _).1
    have j := (max_bounds s n 0 ω).2
    have m := peak_nonneg s n 0 ω
    by_cases w : peak s n 0 ω ≤ a
    · apply le_add_of_le_of_nonneg _ (by positivity)
      by_cases u : Big (physical s n ω) (decode n a) (8*h)
      · rw [show I _ = 1 from ind_true u,mul_one]
        exact le_add_of_nonneg_of_le (by positivity) (j.trans w)
      exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right
        (le_of_not_gt (mt (read_max a₁ b w (8*h)).mpr u)) v.le) d
    refine le_add_of_nonneg_of_le (add_nonneg (by positivity) d) (j.trans ?_)
    rw [le_div_iff₀ (by positivity),pow_add,pow_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a₁.le (le_of_not_ge w) _) m
  obtain ⟨u,e⟩ := peak_moment hs n 0 (1+k)
  have w : Integrable (fun ω => 8*h*a/V n + a*I (physical s n ω)) (law 3 s) :=
    (integrable_const (μ := law 3 s) (8*h*a/V n)).add
    ((state_integrable s n I).const_mul a)
  have q : Integrable (fun ω => maximum s n 0 ω / V n) (law 3 s) := by
    simpa only [pow_one] using max_int hs n 0 1
  have j := integral_mono q (w.add (u.div_const _)) z
  simp only [Pi.add_apply] at j
  rw [integral_add w (u.div_const _),integral_add (integrable_const _)
    ((state_integrable s n I).const_mul _),integral_const_mul,integral_div (a^k),integral_const,
    probReal_univ,one_smul] at j
  rw [Law.prob,spatial_E]
  refine j.trans (add_le_add le_rfl ((div_le_div_of_nonneg_right e (by positivity)).trans_eq ?_))
  rw [exception,pow_add,pow_one]
  field_simp

theorem cap (hs : 0 < s) (u : 2 ≤ a) (b : 2*a < side n)
    (e : Pulse.Exchange (spatialLaw s n) r ε) (h₀ : 2*r < h)
    (j : V n / h ≤ a^2) (p : (h:ℝ) ≤ 2*V n/a^2)
    (t : (∫ ω, Phi s n ω ∂law 3 s) / V n ≤ 1/a^12)
    (y : ε ≤ 1/a^8) {k : ℕ} (i : exception s n a k ≤ 1/a^8)
    (o : exception s n a (1+k) ≤ 1/a^8) :
    (∫ ω, maximum s n 0 ω / V n ∂law 3 s) ≤ 22/a := by
  have v := V_pos n
  have a₀ : 1 ≤ a := by linarith
  have a₁ : 0 < a := by linarith
  have hp : 0 < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  have cy := cycle_price hs a₀ b hp k
  have ce : (spatialLaw s n).prob (fun π => LargeCycle π (decode n a) (3*h)) ≤ 2/a^8 := by
    refine cy.trans ((add_le_add (mul_le_mul (pow_le_pow_left₀ (by positivity) j 2) t
      (div_nonneg (integral_nonneg fun _ => Phi_nonneg ..) v.le) (by positivity)) i).trans_eq ?_)
    field_simp
    ring
  have bg := big_price e (decode_unit n a₁) h₀
  rw [vol_eq] at bg
  have step : 2 * (spatialLaw s n).prob (fun π => LargeCycle π (decode n a) (3*h)) + ε ≤
      5/a^8 := by
    linarith only [ce,y,show 5/a^8=2*(2/a^8)+1/a^8 by ring]
  have be : (spatialLaw s n).prob (fun π => Big π (decode n a) (8*h)) ≤ 5/a^4 := by
    refine bg.trans ((mul_le_mul_of_nonneg_left step (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) j 2)
        (by positivity : 0 ≤ 5/a^8)).trans_eq ?_))
    field_simp
  have z : 8*h*a / V n ≤ 16/a := by
    field_simp
    rw [le_div_iff₀ (by positivity)] at p
    linarith only [p]
  refine (max_price hs a₀ b k h).trans ((add_le_add
    (add_le_add z (mul_le_mul_of_nonneg_left be a₁.le)) (mul_le_mul_of_nonneg_right o a₁.le)).trans ?_)
  have α : a*(5/a^4) ≤ 5/a := by
    field_simp
    nlinarith [one_le_pow₀ (n := 2) a₀]
  have β : 1/a^8*a ≤ 1/a := by
    field_simp
    nlinarith [one_le_pow₀ (n := 6) a₀]
  linarith only [α,β,show 22/a=16/a+5/a+1/a by ring]

open Toth34.Grid Gap

theorem price_ex {m k : ℕ} (u : 2 ≤ a) (h : V n ≤ a^m)
    (b : k.factorial*expBound s ≤ a) (e : m+9 ≤ k) :
    exception s n a k ≤ 1/a^8 := by
  have p : 0 < a := by linarith
  rw [exception,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (V n),← mul_assoc]
  have y := mul_le_mul b h (V_pos n).le p.le
  refine (mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ a^8)).trans ?_
  rw [← pow_succ',← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by omega)

theorem width {B : ℕ} (p : 205 ≤ a) (w : a^16 ≤ base B n) (u : a^2 ≤ V n) :
    let m := ⌈V n / a^2⌉₊
    2*Pulse.window B n < m ∧ V n / m ≤ a^2 ∧ (m:ℝ) ≤ 2*V n/a^2 ∧
      205 / base B n ≤ 1/a^8 := by
  have z : 2 < a := by linarith
  have v := V_pos n
  have t : 1 ≤ a := by linarith
  have b := base_pos B n
  have y : a^3 ≤ base B n := (pow_le_pow_right₀ t (by decide : 3 ≤ 16)).trans w
  have e : 2*a^2 < base B n^10 := by
    have d := mul_lt_mul_of_pos_right z (by positivity : 0 < a^2)
    rw [← pow_succ'] at d
    exact d.trans_le (y.trans (le_self_pow₀
      ((one_le_pow₀ t).trans y) (by decide : (10:ℕ) ≠ 0)))
  let m := ⌈V n / a^2⌉₊
  have c : V n / a^2 ≤ m := Nat.le_ceil _
  have k : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) c
  refine ⟨?_,(div_le_iff₀ k).mpr ((div_le_iff₀' (by positivity)).mp c),?_,?_⟩
  · have d : (Pulse.window B n:ℝ) ≤ V n / base B n^10 := Nat.floor_le (by positivity)
    have g : 2*(Pulse.window B n:ℝ) < m := by
      refine (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 2)).trans_lt
        (lt_of_lt_of_le ?_ c)
      rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_lt_mul_of_pos_left e v]
    exact_mod_cast g
  · have x : 1 ≤ V n / a^2 := (one_le_div (by positivity)).mpr u
    have d : (m:ℝ) < V n/a^2+1 := Nat.ceil_lt_add_one (by positivity)
    rw [mul_div_assoc]
    linarith
  rw [div_le_div_iff₀ b (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ a^8)).trans
    ((pow_succ' a 8).symm.le.trans ((pow_le_pow_right₀ t (by decide : 9 ≤ 16)).trans w))

theorem envelope {B C W : ℕ}
    (b : 100000 ≤ B) (x : Ample B) (y : 8^111 ≤ B)
    (c : 100000 ≤ C) (i : Ample C) (z : 8^111 ≤ C)
    (w : 12 ≤ W) (u : 5*period B ≤ W) (f : 2^W ≤ C) :
    ∀ᶠ s : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      V n ≤ slow C (4*(16*W)) n ^ (C*(8*(4*(16*W))+8)) ∧
      (∫ ω, maximum s n 0 ω / V n ∂law 3 s) ≤ 22 / slow C (4*(16*W)) n := by
  obtain ⟨_,R,_⟩ := (adapt b x y).exists
  obtain ⟨_,P,_⟩ := (adapt c i z).exists
  filter_upwards [selection b x y c i z w u f,Pulse.exchange b x y,
    eventually_gt_atTop 0] with s t ex hs
  let m := C*(8*(4*(16*W))+8)
  let k := m+9
  have d := depth_top (B := C) (W := 4*(16*W)) (by omega) (by omega)
  have l := slow_top (B := C) (W := 4*(16*W)) (by omega) (by omega)
  filter_upwards [t,ex,level_ok c P.a,level_ok b R.a,
    d.eventually (eventually_ge_atTop 1),l.eventually (eventually_ge_atTop 205),
    l.eventually (eventually_ge_atTop (k.factorial*expBound s)),
    l.eventually (eventually_ge_atTop ((1+k).factorial*expBound s)),
    (depth_top (B := B) (W := 100) (by omega) (by omega)).eventually (eventually_ge_atTop 1),
    (base_top (B := B) (by omega)).eventually (eventually_ge_atTop 2),
    (span_top (B := C) (W := W) (by omega) (by omega)).eventually (eventually_ge_atTop 2)] with
      n α ε gc gb e h h₁ h₂ eb q sp
  let a := slow C (4*(16*W)) n
  have a₀ : 1 ≤ a := by unfold a; linarith
  have a₁ : 2 ≤ a := by unfold a; linarith
  have v : V n ≤ a^m := slow_dominates gc.1 (by omega) e
  have a₂ : a^4 ≤ slow C (16*W) n :=
    (slow_le (B := C) (by omega) (W := 16*W) (by omega) n 4).1
  have a₃ : a^16 ≤ slow C W n := by
    have z₁ : a^64 ≤ slow C W n := by
      unfold a
      rw [← mul_assoc]
      exact (slow_le (B := C) (by omega) (W := W) (by omega) n 64).1
    exact (pow_le_pow_right₀ a₀ (by decide : 16 ≤ 64)).trans z₁
  have r := (scope b gb.1 eb q (by omega : period B ≤ W) gc.1 a₀ a₃).1
  have aa : a^2 ≤ V n := (pow_le_pow_right₀ a₀ (by decide : 2 ≤ 16)).trans (r.trans
    ((le_self_pow₀ (by linarith only [q] : 1 ≤ base B n) (by decide : (1000:ℕ) ≠ 0)).trans
      (base_powers gb.1).2.2.2))
  have ah : 2*a < side n := by
    unfold a
    rw [← mul_assoc 4 16 W]
    exact (slow_fit gc.1 w (k := 64) (by decide) sp).1
  obtain ⟨j₁,j₂,j₃,j₄⟩ := width h r aa
  have ss : a^12 ≤ slow C (16*W) n^3 := by
    rw [show 12=4*3 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) a₂ 3
  refine ⟨v,cap hs a₁ ah ε j₁ j₂ j₃ (α.2.trans (one_div_le_one_div_of_le (by positivity) ss)) j₄
    (price_ex a₁ v h₁ le_rfl) (price_ex a₁ v h₂ (by unfold k; omega))⟩

end TraceArc

end PD3
