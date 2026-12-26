module

public import PD3.PortJoined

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

open Slots Current Current.PeriodFlow MeshLift Wind
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m : ℕ}

def netValue (π : Equiv.Perm X) (P : Finset X) (f : X → ℝ) :=
  (∑ x ∈ dead π P, f x)^2

def wordNet (d : Fin 3) (P : Finset (Point 3 n)) (w : List Bond3) :=
  netValue (restrictBox n (Period.transact (endpoint n) w)) P
    (fun x => (wordLift n w x.val d:ℝ))

def actualNet (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (ω : Ω) :=
  netValue (physical s n ω) P (fun x => (lift s n ω x.val d:ℝ))

theorem wordNet_bound (d : Fin 3) (P : Finset (Point 3 n)) (w : List Bond3) :
    |wordNet d P w| ≤ (Fintype.card (Point 3 n):ℝ)^2 * (w.length:ℝ)^2 := by
  let f (x : Point 3 n) := (wordLift n w x.val d:ℝ)
  have u : ∑ x, |f x| ≤ Fintype.card (Point 3 n) * (w.length:ℝ) := by
    simpa using sum_le_card_nsmul univ (fun x => |f x|) (w.length:ℝ)
      (fun _ _ => leg_cap n d w _)
  rw [wordNet,netValue,abs_of_nonneg (sq_nonneg _),← mul_pow]
  have h (T : Finset (Point 3 n)) : |∑ x ∈ T, f x| ≤ Fintype.card (Point 3 n) * (w.length:ℝ) :=
    (abs_sum_le_sum_abs ..).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ T)
      (fun _ _ _ => abs_nonneg _)).trans u)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
    (h (dead (restrictBox n (Period.transact (endpoint n) w)) P)) 2

theorem net_history (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (ω : Ω) :
    wordNet d P (history s n ω) = actualNet s d P ω := by
  unfold wordNet actualNet physical
  rw [box_word]
  rfl

def trialNet (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (m : ℕ)
    (w : Indices 3 n s m → Bool) :=
  netValue (turn (table n s m) w) P (PeriodFlow.block (table n s m) w
    (row (table n s m).circuit.wiring (chargeAt n s m d) w))

theorem trialNet_eq (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (m : ℕ)
    (w : Indices 3 n s m → Bool) :
    wordNet d P (concatenate s (approx s (bonds 3 n) m w)) = trialNet s d P m w := by
  rw [trialNet,block_lift,wordNet,restriction (σ := turn (table n s m) w)
    (f := Period.transact (endpoint n) (concatenate s (approx s (bonds 3 n) m w)))
    (enact 3 n s m (by decide) w)]

theorem net_limit (hs : 0 < s) (d : Fin 3) (P : Finset (Point 3 n)) (r : ℕ) :
    Integrable (fun ω => actualNet s d P ω ^ r) (law 3 s) ∧
    Tendsto (fun m => (joint (gates n s m)).E (fun w => trialNet s d P m w ^ r)) atTop
      (𝓝 (∫ ω, actualNet s d P ω ^ r ∂law 3 s)) := by
  have e := trial_word (n := n) hs (k := 2*r) (C := ((Fintype.card (Point 3 n):ℝ)^2)^r)
    (by positivity) (fun w => wordNet d P w ^ r) (fun w => by
      rw [abs_pow,pow_mul,← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (wordNet_bound d P w) r)
  simp only [net_history,trial,trialNet_eq] at e
  exact e


open CurrentBand

theorem net_sample (P : Finset (Point 3 n)) (d : Fin 3) (w : Indices 3 n s m → Bool) :
    (∑ y, raw d (n := n) (s := s) (m := m) (P,w) y)^2 = trialNet s d P m w := by
  simp only [raw,perWord,restriction (σ := turn (table n s m) w)
    (f := Period.transact (endpoint n) (concatenate s (approx s (bonds 3 n) m w)))
    (enact 3 n s m (by decide) w),← block_visits d w,← dead_sum (table n s m) w]
  rw [sum_comm,trialNet,netValue,← dead_sum (table n s m) w]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  have e (y : Point 3 n) : z.1.2.1.val.1 = y.val ↔ (bond z.1.2.1).x = y :=
    ⟨fun h => Subtype.ext h,congrArg Subtype.val⟩
  simp [countRow,e,ind]


def netMean (s ρ : ℝ) (n : ℕ) (d : Fin 3) :=
  (chooseSet (Point 3 n) ρ).E fun P => ∫ ω, actualNet s d P ω ∂law 3 s

theorem net_convergence (hs : 0 < s) (hp : 0 < p) (b : p ≤ 1) (n : ℕ) (ρ : ℝ)
    (d : Fin 3) :
    Tendsto (fun m => (lot n s ρ p m).E (netSquare d)) atTop (𝓝 (netMean s ρ n d)) := by
  have h : Tendsto (fun m => (rateLaw (Point 3 n) (gates n s m) (ρ*V n)).E
      (fun o => (∑ y, raw d o y)^2)) atTop (𝓝 (netMean s ρ n d)) := by
    unfold netMean rateLaw
    simp only [Law.pair_E,vol_eq,mul_div_cancel_right₀ _ (V_pos n).ne',net_sample]
    apply tendsto_finsetSum univ
    intro P _
    simpa only [pow_one] using ((net_limit hs d P 1).2.const_mul
      ((chooseSet (Point 3 n) ρ).mass P))
  refine h.congr' ?_
  filter_upwards [(limit_size s).eventually (ge_mem_nhds hp)] with m y
  obtain ⟨u,v,_⟩ := mesh_bounds (tor n) hs m (le_trans y b)
  exact (marginal u.le hp (v.trans y) b (gates n s m) (equal_rate hs _ _)
    (ρ*V n) (fun o => (∑ y, raw d o y)^2)).symm


end Conduct
end Gap

end PD3
