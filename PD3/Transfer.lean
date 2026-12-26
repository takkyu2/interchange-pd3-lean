module

public import Upstream
public import PD3.PinMass

/-!
Comparison of the first-phase companion set with the spatial orbit,
and exact transfer to the Poisson word on all physical side lengths.
-/

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Slots Toth34.Torus

namespace PD3

theorem companions_eq {I X : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] (S : Schedule I X) (p : I → Law Bool)
    (w : I → Bool) (x : X) :
    (S.circuit.deck p).companions w x = orbitIn univ (S.spatial w) x := by
  ext y
  simp only [Deck.companions,orbitIn,mem_filter,mem_univ,true_and]
  change (∃ k, (S.circuit.perm w)^[k] (S.circuit.first,x) = (S.circuit.first,y)) ↔ _
  constructor
  · rintro ⟨k,hk⟩
    have h := hk
    rw [S.follow] at h
    obtain ⟨n,rfl⟩ := S.divides k (Prod.mk.inj h).1
    rw [S.repeat_period] at hk
    exact ⟨n,(Prod.mk.inj hk).2⟩
  rintro ⟨n,hn⟩
  exact ⟨_,(S.repeat_period w n x).trans (by rw [hn])⟩

theorem subtype_length {Y : Type} (V : Finset Y) (f : ↥V → ↥V) (g : Y → Y)
    (h : ∀ x : V, (f x).val = g x.val) (x : V) :
    (orbitIn univ f x).card = (orbitIn V g x.val).card := by
  have iter (n : ℕ) (x : V) : (f^[n] x).val = g^[n] x.val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',h,ih,iterate_succ_apply']
  apply card_bij (fun y _ => y.val)
  · intro y hy
    obtain ⟨n,rfl⟩ := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨Subtype.property _,n,(iter n x).symm⟩
  · intro a _ b _ h'
    exact Subtype.ext h'
  intro y hy
  obtain ⟨n,hn⟩ := (mem_filter.mp hy).2
  exact ⟨f^[n] x,mem_filter.mpr ⟨mem_univ _,n,rfl⟩,(iter n x).trans hn⟩

theorem schedule_fraction {I Y : Type} [Fintype I] [DecidableEq I]
    (V : Finset Y) [DecidableEq Y] (S : Schedule I ↥V) (p : I → Law Bool)
    (w : I → Bool) (g : Y → Y) (h : ∀ x : V, (S.spatial w x).val = g x.val) (t : ℕ) :
    (S.circuit.deck p).smallFraction t w = shortMass V g t := by
  unfold Deck.smallFraction shortMass vol
  rw [Fintype.card_coe]
  congr 2
  apply card_bij (fun y _ => y.val)
  · intro x hx
    obtain ⟨_,a⟩ := mem_filter.mp hx
    rw [companions_eq,subtype_length V _ _ h] at a
    exact mem_filter.mpr ⟨x.property,a⟩
  · intro a _ b _ e
    exact Subtype.ext e
  intro x hx
  obtain ⟨hx,e⟩ := mem_filter.mp hx
  refine ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  rw [companions_eq,subtype_length V _ _ h]
  exact e

abbrev Ω := Sample 3
def side (n : ℕ) := n + 3
def volumeN (n : ℕ) := (side n)^3
def V (n : ℕ) : ℝ := volumeN n

theorem size_eq (n : ℕ) : (sites 3 n).card = volumeN n := (sizes 3 n).1
theorem vol_eq (n : ℕ) : vol (Point 3 n) = V n := by
  rw [vol,Fintype.card_coe,size_eq]; rfl
theorem V_pos (n : ℕ) : 0 < V n := vol_eq n ▸ vol_pos (Point 3 n)
theorem V_limit : Tendsto V atTop atTop := by
  unfold V
  simpa [size_eq] using sites_tendsto (d := 3) (by decide)

set_option synthInstance.maxSize 512

def fraction (s : ℝ) (n t : ℕ) (ω : Ω) : ℝ :=
  shortMass (sites 3 n) (box s n ω) t

def badProb (s δ : ℝ) (n t : ℕ) : ℝ :=
  (law 3 s).real {ω | 2*δ < fraction s n t ω}

theorem mesh_fraction (s : ℝ) (n t : ℕ) (φ : ℝ → ℝ) {C : ℝ}
    (h : ∀ r ∈ Set.Icc (0:ℝ) 1, |φ r| ≤ C) :
    Tendsto (fun j =>
      let S := clockSchedule 3 n s j (by decide)
      let p := prior s (bonds 3 n) (bin j)
      (joint p).E fun w => φ ((S.circuit.deck p).smallFraction t w))
    atTop (𝓝 (∫ ω, φ (fraction s n t ω) ∂law 3 s)) := by
  let Y (w : Words 3 s) :=
    φ (shortMass (sites 3 n) (Period.transact (endpoint n) (concatenate s w)) t)
  have a (ω : Ω) : Y (record s (bonds 3 n) ω) = φ (fraction s n t ω) := by
    have eq : concatenate s (record s (bonds 3 n) ω) =
        Period.ordered (bonds 3 n) (pieces s) ω := by
      rw [Period.ordered,← layers_order s,List.flatMap_map]
      rfl
    unfold Y fraction
    rw [eq,funext (Period.torus_action s n ω)]
  have b := bounded_trial_limit s (bonds 3 n) Y (fun _ => h _ (short_mem ..))
  simp_rw [a] at b
  apply b.congr'
  refine Eventually.of_forall fun j => ?_
  apply Law.congr
  intro w
  exact congrArg φ (schedule_fraction _ _ _ _ _ (enact 3 n s j (by decide) w) t).symm

theorem mesh_bad (s δ : ℝ) (n t : ℕ) :
    Tendsto (fun j =>
      let S := clockSchedule 3 n s j (by decide)
      let p := prior s (bonds 3 n) (bin j)
      (joint p).prob fun w => 2*δ < (S.circuit.deck p).smallFraction t w)
    atTop (𝓝 (badProb s δ n t)) := by
  have e := mesh_fraction s n t (fun r => ind (2*δ < r)) (C := 1)
    (fun _ _ => by rw [abs_of_nonneg (ind_mem _).1]; exact (ind_mem _).2)
  have m : MeasurableSet {ω | 2*δ < fraction s n t ω} :=
    measurable_event s n (fun π => 2*δ < shortMass (sites 3 n) π t)
  have b : (∫ ω, ind (2*δ < fraction s n t ω) ∂law 3 s) = badProb s δ n t :=
    integral_indicator_one m
  rw [b] at e
  exact e

end PD3
