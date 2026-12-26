module

public import PD3.ResolBulk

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

open Spectrum

def pinBand (p : ℝ) (G : Ground X) (f : I → ℝ) (T : ℕ) :=
  (chooseSet X p).E fun P => (joint D.p).E ((addPins D P).bandMode G f T)

def cloudFailure (p : ℝ) (C : Chart 3 N G) (B J R r : ℕ) (q : ℝ) (l : List I) :=
  (chooseSet X p).E fun P =>
    (joint D.p).prob (fun w => ¬(addPins D P).openCloud C B J R r q l w)

def stageBill (V : ℝ) (N B j R r t τ u₀ k T H O K₀ : ℕ) (K low s γ ε bad gap depth : ℝ) :=
  let Q := Layout.ceiling B j R r t K low
  bulkPrice N B j R r t τ u₀ K low * V / 2^k +
    6 * (V * briefPrice V K (rate (2^k)) γ ε T r H O
      (rateVolume (T+H) * leakPrice s K₀ H bad gap)) +
    bulkRisk V N B j R r t τ K low * depth + V * defect V K Q bad
variable {C : Chart 3 N G} {q : ℝ} {s : X → X} {f : I → ℝ}
  {T t τ d k : ℕ} {good : (I → Bool) → Prop}

open Layout
variable (C : Chart 3 N G) (a : proper N B J j R r q)
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d) {u₀ : ℕ}
  (fit : fitsCoarse N B j R r t τ u₀ K low) (ud : u₀ ≤ d)
  (y : D.Axial G N f) (e : 16*T ≤ N) (j₀ : T ≤ 2^t) (i : d ≤ T) (p : d^2 ≤ N)
  (c : 2^k ≤ d) (order : D.C.order = l ++ m) (edge : ∀ i, D.C.edge i ∈ G.edges)
  (n : 0 ≤ K) (p₀ : 0 < low) (p₁ : low ≤ 1/2)
include a b top endp line fit ud y e j₀ i p c order edge n p₀ p₁

variable {ε γ : ℝ} {O : ℕ}
    (t₀ : tight (rate (2^k)) ε H) (w₁ : 2*r+1 ≤ H) (w₂ : 2*H+2 ≤ O)
    (t₁ : rate (2^k) < γ)


variable {ρ bad gap depth Z : ℝ} (z : q ≤ low) (rates : ∀ i, (D.p i).mass true = q)
include z rates t₀ w₁ w₂ t₁

theorem pin_bulk :
    let ν := chooseSet X ρ
    let Q := Layout.ceiling B j R r t K low
    D.pinBand ρ G f T ≤
      bulkPrice N B j R r t τ u₀ K low * vol X / 2^k +
      6 * ν.E (fun P => (addPins D P).totalBrief G l K low q r k T H O γ ε) +
      bulkRisk (vol X) N B j R r t τ K low * D.cloudFailure ρ C B J R r q l +
      (Flags.marks I q low).E (D.fault (vol X) Q l K G) +
      2*Q*ν.E (fun P => (addPins D P).imbalance G T f) := by
  intro ν Q
  have h := ν.mono (fun P => (addPins D P).restored_bulk C a b top endp
    (line.more P) fit ud y e j₀ i p c order edge n p₀ p₁ t₀ w₁ w₂ t₁ z rates)
  have id (P : Finset X) : (addPins D P).fault = D.fault := rfl
  simp only [id,Law.add,Law.const_mul,Law.const] at h
  exact h

variable [Nonempty X] {s₀ : ℝ} {r₁ k₁ M T₁ : ℕ}

theorem stage (h₁ : q ≤ 1/128)
    (L : List (List I)) (v : ∀ l ∈ L, G.Sweep D.C.edge l) (o : D.C.order = L.flatten)
    (e₁ : L.length*q ≤ s₀)
    (w₃ : 2*H+2+2*r₁ ≤ O) (d₁ : 0 < r₁) (b₁ : 2*k₁*M ≤ r₁)
    (hp : ρ ∈ Set.Icc 0 1) (g : M ≤ T₁)
    (a₁ : D.outliers G l K low q ≤ bad) (a₂ : D.gapMass ρ M T₁ ≤ gap)
    (u : D.cloudFailure ρ C B J R r q l ≤ depth)
    (m₁ : 2*((Fintype.card I:ℝ)*(q/low)) ≤ K * vol X)
    (rev : ∀ P, (addPins D P).imbalance G T f ≤ Z) :
    D.pinBand ρ G f T ≤
      stageBill (vol X) N B j R r t τ u₀ k T H O k₁ K low s₀ γ ε bad gap depth +
      2*Layout.ceiling B j R r t K low * Z := by
  let Q := Layout.ceiling B j R r t K low
  have q₀ := a.2.2.2.2.2.2
  have j₁ := D.brief_pins rates q₀ z p₀ p₁ n order edge h₁ L v o e₁ C w₃ d₁ b₁
    hp g a₁ a₂ r k T γ ε
  have y₁ := (bulk_nn _ N B j R r t τ u₀ n p₀ (Nat.cast_nonneg (Fintype.card X))).2
  have z₁ : 0 ≤ Q := ceiling_nonneg B j R r t n low
  have i₁ := D.fault_sum n q₀ z p₀ a₁ m₁ Q
  have x₁ := ((chooseSet X ρ).mono rev).trans_eq ((chooseSet X ρ).const _)
  exact (D.pin_bulk C a b top endp line fit ud y e j₀ i p c order edge n p₀ p₁
    t₀ w₁ w₂ t₁ z rates (ρ := ρ)).trans (add_le_add
      (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left j₁ (by norm_num)))
        (mul_le_mul_of_nonneg_left u y₁)) i₁)
      (mul_le_mul_of_nonneg_left x₁ (by change 0 ≤ 2*Q; positivity)))

end Probe
end Gap

end PD3
