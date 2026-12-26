module

public import PD3.BandTraffic

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

variable {e u : Bond3} {w : List Bond3} {x y : Loc} {M R : ℕ}

variable {ω : Ω} {h : n ≤ m}

def boundedLegs (s : ℝ) (n R : ℕ) (ω : Ω) :=
  ∀ x ∈ sites 3 n, moves n (history s n ω) x ≤ R

def includeSite (h : n ≤ m) (x : Point 3 n) : Point 3 m :=
  ⟨x.val,sites_mem.mpr fun i =>
    ⟨(box_inclusion h).1.trans (sites_mem.mp x.property i).1,
      (sites_mem.mp x.property i).2.trans (box_inclusion h).2⟩⟩

theorem include_inj (h : n ≤ m) : Injective (includeSite h) :=
  fun _ _ p => Subtype.ext (congrArg (fun z : Point 3 m => z.val) p)

theorem local_orbit (h : n ≤ m) (q : boundedLegs s n R ω) (u : x ∈ sites 3 n)
    (b : 2*(PD3.radius x + M*R) ≤ n) :
    (box s m ω)^[M] x = (box s n ω)^[M] x ∧
      PD3.radius ((box s n ω)^[M] x) ≤ PD3.radius x + M*R := by
  induction M with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul i R] at b ⊢
    obtain ⟨e,r⟩ := ih (by omega)
    let y := (box s n ω)^[i] x
    have t := q y (iterate_mem (box_mem s n ω) u i)
    have a := compare_word h (history s m ω) y (by
      rw [keep_history h]
      change PD3.radius y ≤ _ at r
      omega)
    rw [keep_history h] at a
    have a₁ : box s m ω y = box s n ω y := by rw [box_word,box_word]; exact a.1
    have a₂ : box s n ω y = y + wordLift n (history s n ω) y := by rw [box_word]; exact a.2
    rw [iterate_succ_apply',iterate_succ_apply',e]
    refine ⟨a₁,?_⟩
    change PD3.radius (box s n ω y) ≤ _
    rw [a₂,← add_assoc]
    exact (radius_subadditive ..).trans (Nat.add_le_add r ((lift_bound ..).trans t))

theorem local_clip (h : n ≤ m) (q : boundedLegs s n R ω) (x : Point 3 n)
    (b : 2*(PD3.radius x.val + M*R) ≤ n) :
    includeSite h x ∈ clipped (physical s m ω) M ↔ x ∈ clipped (physical s n ω) M := by
  rw [clip_short,clip_short]
  apply not_congr
  unfold Long
  refine forall_congr' fun j => forall_congr' fun p => ?_
  have z := Nat.mul_le_mul_right R (show j+1 ≤ M from p)
  have e := (local_orbit (M := j+1) h q x.property (by omega)).1
  rw [Ne,Ne,← Subtype.val_inj,← Subtype.val_inj,iterate_physical,iterate_physical]
  change ¬(box s m ω)^[j+1] x.val = x.val ↔ _
  rw [e]

def nearStarts (n T R : ℕ) := univ.filter fun x : Point 3 n => PD3.radius x.val ≤ T+R

theorem near_traffic (q : boundedLegs s n R ω) (z : 2*(T+R) ≤ n)
    (y : Point 3 n) (p : PD3.radius y.val ≤ T) :
    ∑ x ∈ nearStarts n T R, traffic n d y.val (history s n ω) x.val =
    2*rings (y.val,d) (history s n ω) := by
  rw [← traffic_sum d (history_support s n ω) y]
  refine sum_subset (subset_univ _) ?_
  intro x _ e
  by_contra a
  have u := q x.val x.property
  have b := traffic_near d (history_support s n ω) (y := y.val) (x := x.val) (by omega) a
  exact e (mem_filter.mpr ⟨mem_univ _,by omega⟩)


theorem restrict_sat {X : Type} [DecidableEq X] [Fintype X] (S : Finset X) (f w : X → ℝ)
    (e : ∑ x ∈ S, w x = ∑ x, w x) (b : ∀ x, |f x| ≤ w x) :
    ∑ x, f x = ∑ x ∈ S, f x := by
  refine (sum_subset (subset_univ S) ?_).symm
  intro x hx h
  have v : ∑ z ∈ univ \ S, w z = 0 := by rw [sum_sdiff_eq_sub (subset_univ _),e,sub_self]
  have t := single_le_sum (f := w) (fun y _ => (abs_nonneg _).trans (b y))
    (mem_sdiff.mpr ⟨hx,h⟩)
  exact abs_nonpos_iff.mp ((b x).trans (t.trans_eq v))

theorem saturation (h : n ≤ m) (q : boundedLegs s n R ω) (z : 2*(T+2*R) ≤ n)
    (y : Point 3 n) (p : PD3.radius y.val ≤ T) :
    ∑ x ∈ (nearStarts n T R).image (includeSite h), traffic m d y.val (history s m ω) x.val =
    ∑ x : Point 3 m, traffic m d y.val (history s m ω) x.val := by
  have b : (y.val,d) ∈ bonds 3 n := bonds_mem.mpr y.property
  rw [sum_image (include_inj h).injOn]
  refine Eq.trans ?_ (traffic_sum d (history_support s m ω) (includeSite h y)).symm
  have t := rings_keep (history s m ω) b
  rw [keep_history h] at t
  change _ = 2 * rings (y.val,d) (history s m ω)
  rw [← t,← near_traffic d q (by omega : 2*(T+R) ≤ n) y p]
  refine sum_congr rfl fun x e => ?_
  have m₀ := q x.val x.property
  have a := (mem_filter.mp e).2
  have r := (compare_visits d h y.val (by omega) (history s m ω) x.val (by
    rw [keep_history h]
    omega)).2
  rw [keep_history h] at r
  exact r



theorem via_near (S : Finset (Point 3 n)) (y : Point 3 n)
    (h : ∑ x ∈ S, traffic n d y.val (history s n ω) x.val =
      ∑ x : Point 3 n, traffic n d y.val (history s n ω) x.val) (M : ℕ) :
    clippedField d s n M ω y = ∑ x ∈ S, ind (x ∈ clipped (physical s n ω) M) *
      visits n d y.val (history s n ω) x.val := by
  rw [clippedField,selected_as_sum]
  apply restrict_sat _ _ _ h
  intro x
  rw [abs_mul,abs_of_nonneg (ind_mem _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ind_mem _).2).trans (visits_le ..)

theorem compare_clip (h : n ≤ m) (q : boundedLegs s n R ω)
    (z : 2*(T+2*R+M*R) ≤ n) (y : Point 3 n) (p : PD3.radius y.val ≤ T) :
    clippedField d s m M ω (includeSite h y) = clippedField d s n M ω y := by
  have v := saturation d h q (by omega : 2*(T+2*R) ≤ n) y p
  have w := (near_traffic d q (by omega : 2*(T+R) ≤ n) y p).trans
    (traffic_sum d (history_support s n ω) y).symm
  rw [via_near d _ (includeSite h y) v,via_near d _ _ w,sum_image (include_inj h).injOn]
  refine sum_congr rfl fun x e => ?_
  have m₀ := q x.val x.property
  have a := (mem_filter.mp e).2
  have r := (compare_visits d h y.val (by omega) (history s m ω) x.val (by
    rw [keep_history h]
    omega)).1
  rw [keep_history h] at r
  rw [local_clip h q x (by omega),← r]
  rfl


end CurrentBand
end Gap

end PD3
