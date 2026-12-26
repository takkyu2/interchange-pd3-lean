module

public import PD3.ResolTagLocal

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

variable {q δ ε β γ ρ : ℝ} {o u : Environment I}
  {f : I → ℝ} {T : ℕ} {x y : X}

def maskedTag (G : Ground X) (l : List I) (K low : ℝ) (r : ℕ) (f : I → ℝ) (φ : X → ℝ)
    (a : X) :=
  D.shield G l K low (fun w => (D.wired w.2).tagSite G w.1 r f φ a)

def tagSum (G : Ground X) (l : List I) (K low : ℝ) (r : ℕ) (f : I → ℝ)
    (φ : X → ℝ) (w : Environment I) :=
  ∑ a, D.maskedTag G l K low r f φ a w

def tagPrice (K : ℝ) (T r H R : ℕ) (B : ℝ) :=
  rangeCost (rateVolume (T+H)) (rateVolume (2*(R+1)))
    ((1+K) * (((2*r+1:ℕ):ℝ)/T^3)) 0 B

variable (C : Chart 3 N G) (n : 0 ≤ K) (d : 0 < T)
    (b : ∀ i, |f i| ≤ 1) (w₁ : 2*r+1 ≤ H) (w₂ : 2*H+2 ≤ R)
include C n d b w₁ w₂

theorem tag_variance (l : List I) (q low : ℝ) (x : X) :
    spread (ensemble I q low) (D.tagSum G l K low r f (Tent.weight G T x)) ≤
      tagPrice K T r H R (D.leakMass G l K low q H R x T) := by
  let φ := Tent.weight G T x
  let μ := ensemble I q low
  let F := D.maskedTag G l K low r f φ
  let M := (1+K)*(((2*r+1:ℕ):ℝ)/T^3)
  have m : 0 ≤ M := by unfold M; positivity
  have a (y : X) (w : Environment I) : |F y w| ≤ M :=
    D.shield_bound w m (fun j => Window.tag_bound j C d b x r y)
  have o (w : Environment I) :
      D.tagSum G l K low r f φ w = ∑ y ∈ ball G x (T+H), F y w := by
    symm
    refine sum_subset (subset_univ _) (fun y _ v => ?_)
    have h₁ : T+2*r+1 < G.dist x y := by rw [mem_ball] at v; omega
    by_cases j : D.usable G l K low w
    · simp only [F,maskedTag,shield,ite_eq_left j]
      exact Window.tag_off j C d b x r h₁
    simp only [F,maskedTag,shield,ite_eq_right j]
  rw [funext o]
  refine D.spread_ball C q low x (T+H) (R+1) F (D.leak G l K low H R) m le_rfl a ?_
  intro y w u j h₁ h₂
  obtain ⟨e₁,g₁⟩ := of_not_not h₁
  obtain ⟨e₂,g₂⟩ := of_not_not h₂
  have edges := Window.edges e₁
  have s := j.site_equal (D := D) edges w₂ (show 2*r+1 ≤ 2*H+2 by omega) g₁ g₂ f φ
  simp only [F,maskedTag,shield,ite_eq_left e₁,ite_eq_left e₂,s,sub_self,abs_zero,le_refl]

def brief (G : Ground X) (l : List I) (K low : ℝ) (r : ℕ) (ρ : ℝ) (f : I → ℝ)
    (φ : X → ℝ) (o : Environment I) :=
  D.tagSum G l K low r f φ o + D.atRate G l K low f φ ρ o

def briefPrice (V K ρ γ ε : ℝ) (T r H R : ℕ) (B : ℝ) :=
  2 * tagPrice K T r H R B + 2 * earlyPrice V K ρ γ ε T H R B

theorem brief_variance (a : D.Axial G N f) (j₁ : T ≤ N) (p : 0 < ρ)
    (t : tight ρ ε H) (e : ρ < γ) (l : List I) (q low : ℝ) (x : X) :
    spread (ensemble I q low) (D.brief G l K low r ρ f (Tent.weight G T x)) ≤
    briefPrice (vol X) K ρ γ ε T r H R (D.leakMass G l K low q H R x T) := by
  let F := D.atRate G l K low f (Tent.weight G T x) ρ
  let μ := ensemble I q low
  exact (spread_add μ (D.tagSum G l K low r f (Tent.weight G T x)) F (μ.E F)).trans
    (add_le_add
      (mul_le_mul_of_nonneg_left (D.tag_variance C n d b w₁ w₂ l q low x) (by norm_num))
      (mul_le_mul_of_nonneg_left (D.early_variance C n d j₁ b a p t w₂ l q low x e) (by norm_num)))


omit C n d b w₁ w₂

variable {D} {C : Chart 3 N G} {s : X → X} {good : (I → Bool) → Prop}

omit [DecidableEq X] [Fintype X] in
theorem Window.observe_self (v : D.Window G l h K low) :
    D.observed low (h,D.w) = D := by
  unfold observed
  dsimp only
  rw [← v.rates]

theorem Window.brief_exact (v : D.Window G l h K low)
    (a : D.Layout C B J j R r q l s) (b : D.Sectioned G N f)
    (st : reversible h good D.w) (φ : X → ℝ) (k : ℕ) :
    D.brief G l K low r (rate (2^k)) f φ (h,D.w) =
      D.shortField h k f φ good := by
  have y : D.usable G l K low (h,D.w) := by
    rw [usable,v.observe_self]
    exact v
  simp only [brief,tagSum,maskedTag,atRate,shield,ite_eq_left y,v.observe_self,
    shortField,Layout.earlyTrace]
  rw [← v.rates]
  exact congrArg₂ (· + ·) (v.tag_total a b st φ) rfl


end Probe
end Gap

end PD3
