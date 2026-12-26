module

public import PD3.BandPlain
public import PD3.PortWeighted

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

open Wind CurrentBand Slots MeshLift
set_option synthInstance.maxSize 512
variable {n m h : ℕ} {s q t ρ M : ℝ}

def fourth (F : X → ℝ) := ∑ x, F x ^ 4

theorem word_four (d : Fin 3) (P : Finset (Point 3 n)) (w : List Bond3) :
    |fourth (perWord d P w)| ≤ (vol (Point 3 n))^5 * (w.length:ℝ)^4 := by
  unfold fourth
  rw [abs_of_nonneg (by positivity : 0 ≤ ∑ x, perWord d P w x ^ 4)]
  refine (sum_le_card_nsmul _ _ ((vol (Point 3 n) * w.length)^4) (fun x _ => ?_)).trans_eq ?_
  · have h := pow_le_pow_left₀ (abs_nonneg _) (word_cap d P w x) 4
    simpa only [show 4 = 2*2 from rfl,pow_mul,sq_abs] using h
  rw [nsmul_eq_mul,card_univ]
  unfold vol
  ring

theorem actual_four (hs : 0 < s) (d : Fin 3) (P : Finset (Point 3 n)) :
    Integrable (fun ω => fourth (field d s P ω)) (law 3 s) ∧
      (∫ ω, fourth (field d s P ω) ∂law 3 s) ≤ V n * (16*clockMom s 4) := by
  have a := (trial_word (n := n) hs (k := 4) (C := (vol (Point 3 n))^5)
    (by unfold vol; positivity) _ (word_four d P)).1
  simp only [perWord_history] at a
  have b (x : Point 3 n) (_ : x ∈ univ) := ((clock_mom d hs x 4).1.const_mul 16)
  refine ⟨a,(integral_mono a (integrable_finsetSum _ b) ?_).trans ?_⟩
  · intro ω
    refine sum_le_sum fun x _ => ?_
    have i : |field d s P ω x| ≤ 2*rings (x.val,d) (history s n ω) :=
      (abs_sum_le_sum_abs ..).trans
        ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans
          (col_visits d (history_support s n ω) x))
    have k := pow_le_pow_left₀ (abs_nonneg _) i 4
    rw [show |field d s P ω x|^4 = (field d s P ω x)^4 by
      rw [show 4 = 2*2 from rfl,pow_mul,pow_mul,sq_abs],mul_pow] at k
    norm_num at k
    exact k
  rw [integral_finsetSum _ b]
  simp only [integral_const_mul]
  refine (sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left
    (clock_mom d hs x 4).2 (show (0:ℝ) ≤ 16 by norm_num)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact congrArg (· * _) (vol_eq n)


abbrev sample (n : ℕ) (s : ℝ) (m : ℕ) := SampleSpace (Indices 3 n s m) (Point 3 n)
abbrev draw (n : ℕ) (s : ℝ) (m : ℕ) := Scene (Indices 3 n s m) (Point 3 n)

def raw (d : Fin 3) (o : sample n s m) :=
  perWord d o.1 (concatenate s (approx s (bonds 3 n) m o.2))

def middleBand (n : ℕ) (s ρ : ℝ) (d : Fin 3) (T m : ℕ) :=
  (rateLaw (Point 3 n) (gates n s m) (ρ*V n)).E
    fun o => Tent.band (tor n) (raw d o) T

def middleFourth (n : ℕ) (s ρ : ℝ) (d : Fin 3) (m : ℕ) :=
  (rateLaw (Point 3 n) (gates n s m) (ρ*V n)).E fun o => fourth (raw d o)

theorem middle_band (hs : 0 < s) (n : ℕ) (ρ : ℝ) (d : Fin 3) {T : ℕ} (p : 0 < T) :
    Tendsto (middleBand n s ρ d T) atTop
      (𝓝 (CurrentBand.average d (∅ : Finset (Point 3 n)) s ρ T)) := by
  unfold middleBand CurrentBand.average rateLaw
  simp only [empty_union,Law.pair_E,vol_eq,
    mul_div_cancel_right₀ _ (V_pos n).ne']
  apply tendsto_finsetSum univ
  intro P _
  have t := (trial_word (n := n) hs (k := 2) (C := (vol (Point 3 n))^5)
    (by unfold vol; positivity) _ (fun w => band_cap d P w p)).2
  simp only [trial,perWord_history] at t
  exact t.const_mul _

def fourthMean (n : ℕ) (s ρ : ℝ) (d : Fin 3) :=
  (chooseSet (Point 3 n) ρ).E fun P => ∫ ω, fourth (field d s P ω) ∂law 3 s

theorem middle_four (hs : 0 < s) (n : ℕ) (ρ : ℝ) (d : Fin 3) :
    Tendsto (middleFourth n s ρ d) atTop (𝓝 (fourthMean n s ρ d)) ∧
      fourthMean n s ρ d ≤ V n * (16*clockMom s 4) := by
  constructor
  · unfold middleFourth fourthMean rateLaw
    simp only [Law.pair_E,vol_eq,
      mul_div_cancel_right₀ _ (V_pos n).ne']
    apply tendsto_finsetSum univ
    intro P _
    have t := (trial_word (n := n) hs (k := 4) (C := (vol (Point 3 n))^5)
      (by unfold vol; positivity) _ (word_four d P)).2
    simp only [trial,perWord_history] at t
    exact t.const_mul _
  exact (Law.mono (chooseSet (Point 3 n) ρ) (fun P => (actual_four (n := n) hs d P).2)).trans_eq (Law.const ..)



def normFee (B k h : ℕ) (D W H : ℝ) :=
  11000000000 * (2*(1+64^k) * D + 2*(131^3*W + H)/(2:ℝ)^h) * (16*compareCost B)

def bill (B k h n : ℕ) (s ρ : ℝ) (d : Fin 3) (m : ℕ) :=
  normFee B k h
    (∑ i ∈ Ico h (lastLevel n+1), (i+1:ℝ)^(k+2)*middleBand n s ρ d (2^i) m)
    (V n*rareLimit (tariff B)) (middleFourth n s ρ d m)

def fixedFee (B k h n : ℕ) (s ρ : ℝ) (d : Fin 3) :=
  normFee B k h
    (∑ i ∈ Ico h (lastLevel n+1), (i+1:ℝ)^(k+2)*
      CurrentBand.average d (∅ : Finset (Point 3 n)) s ρ (2^i))
    (V n*rareLimit (tariff B)) (fourthMean n s ρ d)

theorem fee_mono {x y z x' y' z' : ℝ} (a : x ≤ x') (b : y ≤ y') (c : z ≤ z') :
    normFee B k h x y z ≤ normFee B k h x' y' z' := by
  unfold normFee compareCost capacityCost
  gcongr

theorem bill_limit (hs : 0 < s) (B k h n : ℕ) (ρ : ℝ) (d : Fin 3) :
    Tendsto (bill B k h n s ρ d) atTop (𝓝 (fixedFee B k h n s ρ d)) := by
  have t := tendsto_finsetSum (Ico h (lastLevel n+1)) fun i _ =>
    (middle_band hs n ρ d (T := 2^i) (by positivity)).const_mul ((i+1:ℝ)^(k+2))
  exact (((t.const_mul (2*(1+64^k))).add
      (((((middle_four hs n ρ d).1).const_add (131^3*(V n*rareLimit (tariff B)))).const_mul
        2).div_const (2^h))).const_mul 11000000000).mul_const (16*compareCost B)


end Conduct
end Gap

end PD3
