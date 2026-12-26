module

public import PD3.MatchCeiling

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Harmonic (Vertex around moving)
namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}

variable {β σ a τ : ℝ} {ok : Both n t s m → Prop}

def accuracy (a : ℝ) := a^6/11000

def Roomy (β a : ℝ) (R : ℕ) :=
  8 ≤ R ∧ 2 ≤ a*(a^2*(R:ℝ)) ∧ 2*(β+2) ≤ 48*R*accuracy a

theorem roomy_top (β : ℝ) (p : 0 < a) : ∀ᶠ R in atTop, Roomy β a R := by
  have t : 0 < accuracy a := by unfold accuracy; positivity
  filter_upwards [eventually_ge_atTop 8,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/a^3)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(β+2)/(48*accuracy a)))]
    with R h u w
  refine ⟨h,?_,?_⟩
  · exact ((div_le_iff₀ (by positivity)).mp u).trans_eq (by ring)
  exact ((div_le_iff₀ (by positivity)).mp w).trans_eq (by ring)

theorem from_breach (h : P.ClearFor D (R+3)) (q : P.Near (R+3))
    (z : B+1 ≤ R) (p : 0 < a^2*R)
    (f : ∀ w, Close R 0 w → 2 * P.prob.E (P.ceiling α w) ≤ (a^4/54) * (a^2*R))
    (e : P.prob.prob (fun x => ¬P.keep x) ≤ a^4/2) :
    P.Calm α R (a^2) a (P.breach (B := B) α R a) := by
  refine ⟨fun c => P.breach_prob α c z p f e,?_⟩
  intro j ω v d g
  have s : P.keep ω := of_not_not (fun w => g (Or.inl w))
  refine ⟨⟨s,v⟩,(mul_le_mul_of_nonneg_left (pre_le h q s α j (by omega) d)
    zero_le_two).trans (le_of_not_gt fun w => ?_)⟩
  exact g (Or.inr ⟨_,(mark j).between false j.2,w⟩)

theorem flat_effect (g : (team A ρ σ l L H ok).ClearFor D (R+3))
    (q : (team A ρ σ l L H ok).Near (R+3))
    (u : Funded A β ρ l) (v : Funded A β σ L) (hb : 0 ≤ β)
    (p : 0 < a) (z : a ≤ 1) (r : Roomy β a R)
    (f : Flat (pooled n t s ρ σ A.p m) (profile A l L α) ok R H (accuracy a))
    (e : (pooled n t s ρ σ A.p m).prob (fun x => ¬ok x) ≤ a^4/2) :
    let P := team A ρ σ l L H ok
    P.prob.E (P.effect α (R/8)) ≤ volume (R/8) * (a * price A s β) := by
  have y := r.1
  have w : 0 < R := by omega
  refine team_effect (from_breach g q (by omega) (by positivity) ?_ e) g u v hb p z y r.2.1
  intro i h
  refine (mul_le_mul_of_nonneg_left (ceiling_mean u v f h) zero_le_two).trans ?_
  have t := r.2.2
  unfold accuracy at t ⊢
  linarith only [t,mul_nonneg (by positivity : (0:ℝ) ≤ R) (pow_nonneg p.le 6)]

def readySite (A : Setup) (l : List (Indices 3 n s m)) (D : Depth) (R : ℕ) (x : Root n s m) :=
  Sound A l D R x ∧ Neighbors R (Adherent A l) x

def readyPair (A : Setup) (l : List (Indices 3 n s m)) (L : List (Indices 3 t s m))
    (D : Depth) (R : ℕ) : Both n t s m → Prop :=
  Sum.elim (readySite A l D R) (readySite A L D R)

theorem ready_pair (h : D.span R ≤ H) (e : D.step+1 ≤ H)
    (x : 2*H < side n) (y : 2*H < side t) :
    let P := team A ρ σ l L H (readyPair A l L D R)
    P.ClearFor D R ∧ P.Near R := by
  refine ⟨⟨?_,h,e,fun z _ => sign_abs z⟩,?_⟩
  · rintro (w|w) k
    · exact ⟨(show readySite A l D R w from k).1,x⟩
    exact ⟨(show readySite A L D R w from k).1,y⟩
  rintro (w|w) k
  · exact (show readySite A l D R w from k).2
  exact (show readySite A L D R w from k).2

theorem pair_prob (a : (rooted (lot n s ρ A.p m)).prob (fun x => ¬readySite A l D R x) ≤ τ)
    (b : (rooted (lot t s σ A.p m)).prob (fun x => ¬readySite A L D R x) ≤ τ) :
    (pooled n t s ρ σ A.p m).prob (fun x => ¬readyPair A l L D R x) ≤ τ := by
  rw [Law.prob,pooled,half_E,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add a b).trans_eq (by ring)

variable {q : ℕ}

theorem site_choice (v : Matched s A β q) (p : 0 < τ) (R : ℕ) :
    ∃ D : Depth, ∀ e : ℕ, ∀ᶠ n in atTop,
    ∀ ρ, Region e q n ρ → ∀ᶠ m in atTop, ∀ l : List (Indices 3 n s m), Funded A β ρ l →
      (rooted (lot n s ρ A.p m)).prob (fun x => ¬readySite A l D R x) ≤ τ := by
  have u := half_pos p
  obtain ⟨D,z⟩ := v.2 _ u R
  refine ⟨D,fun e => ?_⟩
  have b := count_pos R
  filter_upwards [z e,adherent_small A (div_pos u b) e] with n h k
  intro ρ g
  filter_upwards [h ρ g] with m w
  intro l d
  exact (and_bound _ (w l d) (neighbors_bound _ R _ (k _ g.1 g.2.2 d))).trans_eq
    (by rw [mul_div_cancel₀ _ b.ne',add_halves])

end Panel
end Gap.Sync

end PD3
