module

public import PD3.PathComparison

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


/-- Keep the order and its root labels, and scramble just the incoming vectors. -/
def scrambled (t : Test I) : Test I :=
  fun S ρ x b => (shuffle S).E fun σ => t S ρ x (b ∘ σ)

theorem scrambled_small {f : Test I} (h : Small f L) : Small (scrambled f) L :=
  fun _ _ _ _ => (abs_mean _ (fun _ => h ..)).trans_eq (Law.const ..)

theorem scrambled_smooth (p : 0 ≤ L) (h : Stable F L) :
    Smooth (scrambled (display (I := I) F)) (L * vol I) := by
  intro S ρ x b y c e q g
  rw [scrambled,scrambled,← Law.sub]
  have a (σ : Perm I) : |display F S ρ x (b ∘ σ) - display F S ρ y (c ∘ σ)| ≤
      L * vol I * e := display_smooth p h S ρ (x ∘ σ) (b ∘ σ) (y ∘ σ) (c ∘ σ) e q
        (fun i d => g (σ i) d)
  exact (abs_mean _ a).trans_eq (Law.const ..)

theorem display_shift (h : σ.support ≤ S) (F : Reader k) (ρ : Perm I)
    (x : I → ℝ) (b : I → R3) :
    display F S (relabel σ ρ) x b = display F S ρ x (b ∘ σ) := by
  rw [display,display,over_shift h,fractions_image h]
  refine over_congr fun a _ => congrArg (F _) ?_
  funext i u d
  rw [sketch,sketch,comp_apply,march,march,prefix_image,sum_image σ.injective.injOn]
  rfl

theorem scrambled_redraw (s : ℝ) (n r : ℕ) (F : Reader k) (ω : Ω) :
    redraw s n r (scrambled (display (I := I) F)) ω =
      redraw s n r (display (I := I) F) ω := by
  rw [redraw_eq,redraw_eq]
  refine Law.congr _ fun y => ?_
  rw [← relabel_mean _ (fun ρ => display F (liveSet s n ω r y) ρ
    (xLength s n ω y) (xVector s n ω y))]
  refine Law.congr _ fun ρ => ?_
  exact shuffle_congr fun σ h => (display_shift h F ρ _ _).symm

theorem scramble_cost (s : ℝ) (n r : ℕ) (p : Light F) :
    avg s n r (display (I := I) F) - avg s n r (scrambled (display (I := I) F)) =
      (∫ ω, vectorGap s n r (scrambled (display (I := I) F)) ω ∂law 3 s) -
      ∫ ω, vectorGap s n r (display (I := I) F) ω ∂law 3 s := by
  have e := congrArg (fun f => ∫ ω, f ω ∂law 3 s)
    (funext (scrambled_redraw (I := I) s n r F))
  have a := display_small (I := I) p
  have b := scrambled_small a
  dsimp only [redraw] at e
  rw [integral_add (xRead_int b s n r) (vectorGap_int b s n r),
    integral_add (xRead_int a s n r) (vectorGap_int a s n r)] at e
  unfold avg
  linarith only [e]

theorem scramble_limit (a : VectorReorders s R) (c : 0 ≤ L) (f : Light F) (g : Stable F L)
    (q : ℕ) :
    Tendsto (fun n => avg s n (R n) (display (I := Fin (logRank q n)) F) -
      avg s n (R n) (scrambled (display (I := Fin (logRank q n)) F))) atTop (𝓝 0) := by
  obtain ⟨z,u,v⟩ := a _ _ _ (logRank_slow q) (slow_const 1)
    ((slow_const L).mul (logRank_slow q))
  have t := u.limit.add u.limit
  rw [zero_add] at t
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [v] with n e
  rw [Real.norm_eq_abs,scramble_cost s n (R n) f]
  have b := e zero_le_one (mul_nonneg c (Nat.cast_nonneg _)) _ (Fintype.card_fin _)
  refine (abs_sub ..).trans (add_le_add (b _ (scrambled_small (display_small f)) ?_)
    (b _ (display_small f) ?_))
  · simpa only [vol,Fintype.card_fin] using
      scrambled_smooth (I := Fin (logRank q n)) c g
  simpa only [vol,Fintype.card_fin] using display_smooth (I := Fin (logRank q n)) c g


def randomRead (F : Reader k) : Test I := scrambled (display F)

def Rearranged (s : ℝ) (R : ℕ → ℕ) :=
  ∀ k (F : Reader k) (L : ℝ), 0 ≤ L → Light F → Stable F L → ∀ᶠ q in atTop,
    Tendsto (fun n => testAt s n k (read F) -
      avg s n (R n) (randomRead (I := Fin (logRank q n)) F)) atTop (𝓝 0)

theorem shuffled (a : Compares s R) (b : VectorReorders s R) : Rearranged s R := by
  intro k F L p f g
  filter_upwards [a k F L p f g] with q z
  simpa only [sub_add_sub_cancel,zero_add,randomRead] using z.add (scramble_limit b p f g q)

/-- A comparison in the actual clock law, before identifying any matrix limit.
Every fixed Lipschitz test can use all times of the top paths simultaneously. -/
theorem rearrangement :
    ∀ᶠ s : ℝ in atTop, ∃ R m, admissible m R ∧ VectorReorders s R ∧ SnapMix s R ∧
      BatchSmall (fun q => budgetAvg s R (logRank q)) ∧ Rearranged s R ∧
      ∀ K : ℝ, 0 ≤ K → (RankedEnds s K ↔ GramLimit s K R) := by
  filter_upwards [Detect.endpoint_detection,compare_paths] with s e g
  obtain ⟨R,m,p,a,b,_,_,t,h⟩ := e
  refine ⟨R,m,p,a,b,t,shuffled (g m R p t) a,?_⟩
  intro K hk
  obtain ⟨u,v,w,_⟩ := h K hk
  exact (u.trans v).trans w


end ArcRoot

end PD3
