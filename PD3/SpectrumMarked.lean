module

public import PD3.SpectrumMasked

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  {l : List I} {h : I → Bool} {f : I → ℝ}
  {q : ℝ} {s δ : ℝ}
open Probe Probe.Layout

variable (C : Chart 3 N G) (D : Probe I X) {n : ℕ} {tail : List I}

abbrev addPins (D : Probe I X) (R : Finset X) : Probe I X := {D with A := D.A ∪ R}

abbrev extend (D : Probe I X) (U : Finset (I × X)) :=
  addPins D (slice D.i₀ U)

abbrev full (D : Probe I X) := face D.i₀ (univ : Finset X)

theorem full_sub (R : Finset X) : (addPins D R).P ⊆ full D :=
  image_mono _ (subset_univ _)

theorem full_card : (full D).card = Fintype.card X := by
  rw [full,face,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),card_univ]

theorem more {U : Finset (I × X)} (a : U ⊆ full D) (R : Finset X) :
    (addPins D R).P ∪ U = (addPins (extend D U) R).P := by
  ext ⟨i,y⟩
  by_cases t : i = D.i₀
  · subst i
    simp [Probe.P,pins,Probe.i₀,Probe.C₀]
    tauto
  have k : (i,y) ∉ U := fun m => t ((in_face ..).mp (a m)).1
  simp [Probe.P,pins,k,show i ≠ D.C.circuit.first from t]

theorem more_line (line : Gap.diagonal C (lengthNeeded e d) ⊆ insert D.x D.A)
    (U : Finset (I × X)) (R : Finset X) :
    Gap.diagonal C (lengthNeeded e d) ⊆
      insert (addPins (extend D U) R).x (addPins (extend D U) R).A := by
  exact line.trans (insert_subset_insert D.x
    (Subset.trans subset_union_left subset_union_left))

def amount (D : Probe I X) (C : Chart 3 N G) (f : I → ℝ) (B J R r n d τ e : ℕ) (q K low M : ℝ)
    (l : List I) :=
  (Flags.marks I q low).E (fun h =>
    ind (Flags.Complete D.C G l K h) *
      (joint (Flags.rates low h)).E (fun w =>
        demand D.C₀.wiring D.P (coeff M d τ) (tests D G f τ) w (Flags.rates low h)
          (D.openCloud C B J R r q l) e n ^ (e+1)))

def budget (ν : Law (Finset X)) (D : Probe I X) (C : Chart 3 N G)
    (B J R r e : ℕ) (q K low : ℝ) (l : List I) :=
  ν.E fun R' => hazard (addPins D R') C B J R r e q l D.p K low

end Spectrum
end Gap

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  {l : List I} {h : I → Bool} {f : I → ℝ}
  {q : ℝ} {s δ : ℝ}
open Probe Probe.Layout

variable (C : Chart 3 N G) (D : Probe I X) {n : ℕ} {tail : List I}
variable (a : proper N B J j R r q) (b : D.Sectioned G N f)
  (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (ord : D.C.order = l ++ tail) (ed : ∀ i, D.C.edge i ∈ G.edges)
  (kp : 0 ≤ K) (p₀ : 0 < low) (p₁ : low ≤ 1/2)
  (m : Fits M N d) (space : 4 * lengthNeeded e d < N) (r₀ : r ≤ d)
  (line : Gap.diagonal C (lengthNeeded e d) ⊆ insert D.x D.A)
  (x : weight n τ e (price N B j R r t τ e K low) ≤ M)

include a b top endp ord ed kp p₀ p₁ m space r₀ line x

theorem amount_mean (z : q ≤ low) (rates : ∀ i, (D.p i).mass true = q)
    (ν : Law (Finset X)) (U : Finset (I × X)) :
    ν.E (fun Z => amount (addPins (extend D U) Z) C f B J R r n d τ e q K low M l) ≤
      primary n d τ e (vol X) K M (price N B j R r t τ e K low) +
        damage n d τ e (vol X) K M (price N B j R r t τ e K low) *
          budget ν (extend D U) C B J R r e q K low l := by
  refine (ν.mono (fun Z => masked_average C (addPins (extend D U) Z)
    a b top endp ord ed kp p₀ p₁ m space r₀ (more_line C D line U Z) x z rates)).trans_eq ?_
  rw [Law.add,Law.const,Law.const_mul]
  rfl

end Spectrum
end Gap

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  {l : List I} {h : I → Bool} {f : I → ℝ}
  {q : ℝ} {s δ : ℝ}
open Probe Probe.Layout

variable (C : Chart 3 N G) (D : Probe I X) {n : ℕ} {tail : List I}
variable (ν : Law (Finset X))

def marked (D : Probe I X) (G : Ground X) (f : I → ℝ) (d τ e : ℕ) (q K low M : ℝ)
    (l : List I) :=
  (Flags.marks I q low).E fun h =>
    ind (Flags.Complete D.C G l K h) * (joint (Flags.rates low h)).E fun w =>
      total D.C₀.wiring D.P (coeff M d τ) (tests D G f τ) w ^ (e+1)

def markedDiag (D : Probe I X) (G : Ground X) (f : I → ℝ) (d τ e : ℕ) (q K low M : ℝ)
    (l : List I) :=
  (Flags.marks I q low).E fun h =>
    ind (Flags.Complete D.C G l K h) * (joint (Flags.rates low h)).E fun w =>
      Moment.diagonal D.C₀.wiring (full D) (coeff M d τ) (tests D G f τ) w e

theorem draw (f : I → ℝ) (B J R r d τ e : ℕ) (q K low : ℝ) (m : 0 ≤ M) (l : List I) :
    ∃ U ⊆ full D,
      ν.E (fun Z => marked (addPins D Z) G f d τ e q K low M l) ≤
        2*master e * markedDiag D G f d τ e q K low M l +
          ν.E (fun Z => amount (addPins (extend D U) Z) C f B J R r
            (Fintype.card X) d τ e q K low M l) := by
  let μ := ν.pair (Flags.marks I q low)
  let P := fun o : Finset X × (I → Bool) => (addPins D o.1).P
  let p := fun o : Finset X × (I → Bool) => Flags.rates low o.2
  let ok := fun o : Finset X × (I → Bool) =>
    Flags.Complete D.C G l K o.2
  let good := fun (o : Finset X × (I → Bool)) U =>
    (addPins (extend D U) o.1).openCloud C B J R r q l
  obtain ⟨U,a,v⟩ := weighted_pins D.C₀.wiring (coeff M d τ) (tests D G f τ)
    μ P p good e ok (full D) (coeff_pos m d τ) (conserved_tests D G f τ)
  have j (Z : Finset X) : (addPins D Z).P ∪ full D = full D :=
    union_eq_right.mpr (full_sub D Z)
  simp only [μ,Law.pair_E,P,p,ok,good,j,full_card,more D a,Law.const] at v
  exact ⟨U,a,v⟩

end Spectrum
end Gap

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  {l : List I} {h : I → Bool} {f : I → ℝ}
  {q : ℝ} {s δ : ℝ}
open Probe Probe.Layout

variable (C : Chart 3 N G) (D : Probe I X) {tail : List I}
variable (a : proper N B J j R r q) (b : D.Sectioned G N f)
  (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (ord : D.C.order = l ++ tail) (ed : ∀ i, D.C.edge i ∈ G.edges)
  (kp : 0 ≤ K) (p₀ : 0 < low) (p₁ : low ≤ 1/2)
  (m : Fits M N d) (space : 4 * lengthNeeded e d < N) (r₀ : r ≤ d)
  (line : Gap.diagonal C (lengthNeeded e d) ⊆ insert D.x D.A)
  (x : weight (Fintype.card X) τ e (price N B j R r t τ e K low) ≤ M)

include a b top endp ord ed kp p₀ p₁ m space r₀ line x

theorem marked_bound (z : q ≤ low) (rates : ∀ i, (D.p i).mass true = q)
    (ν : Law (Finset X)) {H : ℝ}
    (u : ∀ U ⊆ full D, budget ν (extend D U) C B J R r e q K low l ≤ H) :
    ν.E (fun Z => marked (addPins D Z) G f d τ e q K low M l) ≤
      2*master e * markedDiag D G f d τ e q K low M l +
      (primary (Fintype.card X) d τ e (vol X) K M (price N B j R r t τ e K low) +
        damage (Fintype.card X) d τ e (vol X) K M (price N B j R r t τ e K low) * H) := by
  obtain ⟨U,p,k⟩ := draw C D ν f B J R r d τ e q K low m.positive.le l
  exact k.trans (add_le_add le_rfl ((amount_mean C D a b top endp ord ed kp p₀ p₁ m
    space r₀ line x z rates ν U).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (u U p)
      (damage_pos _ _ _ _ K (by unfold vol; positivity) m.positive.le (price_pos ..))))))

end Spectrum
end Gap

end PD3
