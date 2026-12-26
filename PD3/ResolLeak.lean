module

public import PD3.ResolMiss
public import PD3.SpectrumMarked

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


open Current.Resol

variable {s q p : ℝ} {k M T O : ℕ}
  (u : ∀ i, (D.p i).mass true = q) (a : 0 ≤ q) (z : q ≤ low)
  (p₀ : 0 < low) (p₁ : low ≤ 1/2) (n : 0 ≤ K)
  (order : D.C.order = l ++ m) (edge : ∀ i, D.C.edge i ∈ G.edges)

def outliers (G : Ground X) (l : List I) (K low q : ℝ) :=
  (Flags.marks I q low).prob fun h => ¬Flags.Complete D.C G l K h

include u a z p₀ p₁ n order edge

theorem leak_bound (H O : ℕ) :
    D.lost G l K low q H O ≤ vol X * D.outliers G l K low q +
      (joint D.p).E (fun w => ∑ x, ind (¬ D.sheltered G x (2*H+2) O w)) := by
  let μ := ensemble I q low
  let F (h : I → Bool) := ind (¬Flags.Complete D.C G l K h)
  let L (x : X) (w : I → Bool) := ind (¬ D.sheltered G x (2*H+2) O w)
  have t (x : X) :
      μ.prob (D.leak G l K low H O x) ≤ D.outliers G l K low q + (joint D.p).E (L x) := by
    have g (o : Environment I) (e : 0 < μ.mass o) :
        ind (D.leak G l K low H O x o) ≤ F o.1 + L x o.2 := by
      by_cases h : Flags.Complete D.C G l K o.1
      · have v : D.usable G l K low o :=
          ⟨(ensemble_pos q low |>.mp e).2,rfl,p₀,p₁,n,h,⟨m,order⟩,edge⟩
        exact le_add_of_nonneg_of_le (ind_mem _).1 (ind_mono fun c y => c ⟨v,y⟩)
      unfold F
      rw [ind_true h]
      exact le_add_of_le_of_nonneg (ind_mem _).2 (ind_mem _).1
    have i := μ.mono_on g
    unfold μ at i
    rw [Law.add,ensemble_marks q low F,ensemble_actual q low a z p₀ (by linarith) D.p u (L x)] at i
    exact i
  refine (sum_le_sum (fun x (_ : x ∈ univ) => t x)).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,vol,Law.sum]


open Spectrum Real
variable [Nonempty X] (c : q ≤ 1/128)
    (L : List (List I)) (v : ∀ l ∈ L, G.Sweep D.C.edge l) (o : D.C.order = L.flatten)
    (e : L.length*q ≤ s)
    (C : Chart 3 N G) (w : 2*H+2+2*r ≤ O) (d : 0 < r) (b : 2*k*M ≤ r)
    (hp : p ∈ Set.Icc 0 1) (g : M ≤ T)
include c v o e C w d b hp g

def leakPrice (s : ℝ) (k H : ℕ) (bad gap : ℝ) :=
  bad + rateVolume (2*H+2) * ((2*k:ℝ) * gap + 4*exp (64*s-(k:ℝ)/2))

theorem lost_mean :
    (chooseSet X p).E (fun P => (addPins D P).lost G l K low q H O) ≤
      vol X * leakPrice s k H (D.outliers G l K low q) (D.gapMass p M T) := by
  have j (P : Finset X) :
      (addPins D P).lost G l K low q H O ≤ vol X * D.outliers G l K low q +
      rateVolume (2*H+2) * ((2*k:ℝ) * D.missing M P + vol X * (4 * exp (64*s - (k:ℝ)/2))) :=
    ((addPins D P).leak_bound u a z p₀ p₁ n order edge H O).trans (add_le_add le_rfl
      ((addPins D P).mean_exposure u a c L v o e C edge w d b
        (P := P) (subset_union_right.trans (subset_insert ..))))
  have t := (chooseSet X p).mono j
  simp only [Law.add,Law.const,Law.const_mul] at t
  refine t.trans ?_
  have y := mul_le_mul_of_nonneg_left (D.missing_mean hp g)
    (by unfold rateVolume; positivity : 0 ≤ rateVolume (2*H+2) * (2*k:ℝ))
  unfold leakPrice
  linarith only [y]



theorem brief_pins {bad gap : ℝ} (a₁ : D.outliers G l K low q ≤ bad)
    (a₂ : D.gapMass p M T ≤ gap) (r₀ j₀ T₀ : ℕ) (γ ε : ℝ) :
    (chooseSet X p).E (fun P => (addPins D P).totalBrief G l K low q r₀ j₀ T₀ H O γ ε) ≤
      vol X * briefPrice (vol X) K (rate (2^j₀)) γ ε T₀ r₀ H O
        (rateVolume (T₀+H) * leakPrice s k H bad gap) := by
  apply brief_mean C (chooseSet X p) (fun P => addPins D P)
  apply (D.lost_mean u a z p₀ p₁ n order edge c L v o e C w d b hp g).trans
  have t : 0 ≤ rateVolume (2*H+2) := by unfold rateVolume; positivity
  have u₀ : 0 ≤ vol X := by unfold vol; positivity
  unfold leakPrice
  gcongr


end Probe
end Gap

end PD3
