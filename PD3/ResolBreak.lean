module

public import PD3.ResolLeak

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

open Real
variable {q s : ℝ}

def defect (V K Q bad : ℝ) :=
  8 * (bad * (2 * ((1+K)*V))^2 + 16 * exp (-V)) + bad * Q^2

omit [DecidableEq X] in
theorem fault_sum (n : 0 ≤ K) (a : 0 ≤ q) (z : q ≤ low) (p₀ : 0 < low)
    {bad : ℝ} (j₀ : D.outliers G l K low q ≤ bad)
    (h : 2*((Fintype.card I:ℝ)*(q/low)) ≤ K * vol X) (Q : ℝ) :
    (Flags.marks I q low).E (D.fault (vol X) Q l K G) ≤ vol X * defect (vol X) K Q bad := by
  let μ := Flags.marks I q low
  let A := fun h => ¬Flags.Complete D.C G l K h
  let M := (1+K)*vol X
  have v : 0 ≤ vol X := Nat.cast_nonneg _
  have b := Wind.flag_tail A a p₀ z (show 0 ≤ M by unfold M; positivity)
    (V := vol X) (by dsimp [M]; linarith only [h])
  have r : D.fault (vol X) Q l K G = fun h =>
      vol X * (8 * (ind (A h) * (Flags.count univ h:ℝ)^2) + ind (A h) * Q^2) := by
    funext h
    unfold fault A
    ring
  rw [r,Law.const_mul,Law.add,Law.const_mul,Law.mul_const]
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (b.trans (add_le_add (mul_le_mul_of_nonneg_right j₀ (sq_nonneg _)) le_rfl))
    (by norm_num)) (mul_le_mul_of_nonneg_right j₀ (sq_nonneg _))) v

def irregular (V s δ low : ℝ) :=
  8*V*exp (-(δ/low)/2) + V*exp (-(32*s/low)/2)

omit [DecidableEq X] in
theorem outliers_le (a : 0 ≤ q) (z : q ≤ low) (p₀ : 0 < low)
    (L W : List (List I)) (v : ∀ l ∈ L, G.Sweep D.C.edge l) (o : D.C.order = L.flatten)
    (w : ∀ i ∈ W, G.Sweep D.C.edge i) (k : W.flatten.Nodup)
    {δ : ℝ} (e : L.length*q ≤ s) (i : δ ≤ W.length*q) (f : (G.edges.card:ℝ) ≤ 8*vol X) :
    D.outliers G W.flatten (32*s/low) low q ≤ irregular (vol X) s δ low := by
  apply (Flags.regular D.C a p₀ z L W v o w k e i).trans
  exact add_le_add (mul_le_mul_of_nonneg_right f (exp_pos _).le) le_rfl

omit [DecidableEq I] [Fintype I] [Fintype X] in
theorem PinSpan.weaken {D : Probe I X} {u v : ℕ} (b : D.PinSpan G N r v) (a : r ≤ u)
    (g : u ≤ v) : D.PinSpan G N r u := by
  obtain ⟨_,t,W,k,h,e⟩ := b
  exact ⟨a,g.trans t,W,fun x j i m => k x j i (m.trans g),h,e⟩

omit [DecidableEq I] [Fintype I] [Fintype X] in
theorem PinSpan.more {D : Probe I X} {u : ℕ} (b : D.PinSpan G N r u) (P : Finset X) :
    (Spectrum.addPins D P).PinSpan G N r u := by
  obtain ⟨a,t,W,k,h,e⟩ := b
  exact ⟨a,t,W,k,h,e.trans (insert_subset_insert D.x subset_union_left)⟩

end Probe
end Gap

end PD3
