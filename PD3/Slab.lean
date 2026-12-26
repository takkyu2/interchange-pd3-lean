module

public import PD3.RoamScale
public import PD3.HighRemainder

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Grid
namespace Gap.Wind
open PD3.Dyadic MarkedCurrent Pin Pulse
variable {s : ℝ} {n t i M : ℕ} {ω : Ω} {x : Point 3 n}
/-- A slab defined by the first periodic coordinate only. -/
def slab {n : ℕ} (x : Point 3 n) :=
  univ.filter (fun y => ∃ z, code n (sideR n/8) x y z)

theorem slab_contains (x : Point 3 n) :
    ball (ground 3 n (by decide)) x (side n/16) ⊆ slab x := by
  intro y hy
  obtain ⟨v,hv,g⟩ := (chart 3 n (by decide)).near (mem_ball.mp hy)
  change project n v = y at hv
  change Close (side n/16) x.val v at g
  refine mem_filter.mpr ⟨mem_univ _,v 0-x.val 0,?_,?_⟩
  · have a : |((v 0-x.val 0:ℤ):ℝ)| ≤ ((side n / 16:ℕ):ℝ) := by
      rw [← Int.cast_abs,← Int.cast_natCast]
      exact Int.cast_le.mpr (g.symm 0)
    have b : (8:ℝ) * ((side n / 16:ℕ):ℝ) ≤ sideR n := by
      unfold sideR; exact_mod_cast (by omega : 8 * (side n/16) ≤ side n)
    linarith
  rw [sub_add_cancel,side,Nat.cast_add,Nat.cast_ofNat]
  exact Int.modEq_iff_dvd.mp (Grid.same.mp ((canonical_project y).trans hv.symm) 0)

theorem slab_code (x : Point 3 n) (a : ℝ)
    (v : |(S s n ω x.val t 0:ℝ)| ≤ a) :
    code n a x ((physical s n ω)^[t] x) (S s n ω x.val t 0) := by
  refine ⟨v,?_⟩
  rw [iterate_physical]
  exact S_mod ..

theorem confined (z : peak s n 0 ω ≤ rangeStep n)
    (e : ¬ roam x (slab x) M (physical s n ω)) (h : t ≤ M) :
    |(S s n ω x.val t 0:ℝ)| ≤ sideR n/8 := by
  have p := sideR_pos n
  induction t with
  | zero => simp [S]; positivity
  | succ t ih =>
    have m : (physical s n ω)^[t+1] x ∈ slab x :=
      of_not_not fun y => e ⟨_,h,y⟩
    obtain ⟨v,a,b⟩ := (mem_filter.mp m).2
    have u : |(S s n ω x.val (t+1) 0:ℝ)| ≤ sideR n/8 + rangeStep n := by
      rw [S,sum_range_succ,Pi.add_apply,Int.cast_add]
      exact (abs_add_le ..).trans (add_le_add (ih (by omega))
        ((le_peak s n 0 ω (iterate_mem (box_mem s n ω) x.property _)).trans z))
    have q : 2 * (sideR n/8 + rangeStep n) < side n := by
      change 2*(sideR n/8 + sideR n/3) < sideR n
      linarith
    rw [code_unique q (slab_code x _ u)
      (show code n _ x _ v from ⟨a.trans (le_add_of_nonneg_right (step_pos n).le),b⟩)]
    exact a

theorem winding_roams (z : peak s n 0 ω ≤ rangeStep n)
    (h : life s n x.val ω ≤ M)
    (c : D s n ω (orbitIn (sites 3 n) (box s n ω) x.val) 0 ≠ 0) :
    roam x (slab x) M (physical s n ω) := by
  by_contra e
  have a := confined z e h
  rw [life,endpoint_lift s n ω x.property] at a
  have b := D_min (mem_image.mpr ⟨x.val,x.property,rfl⟩) c
  change sideR n ≤ _ at b
  linarith only [a,b,sideR_pos n]


theorem roam_max (e : roam x (slab x) M (physical s n ω)) :
    sideR n ^ 2 ≤ 64 * rootMax s n M x.val ω := by
  obtain ⟨j,h,u⟩ := e
  let σ := physical s n ω
  let a := (orbitIn univ σ x).card
  have p : 0 < a := card_pos.mpr ⟨_,self_mem _ (mem_univ _)⟩
  have k : IsPeriodicPt σ a x := first_lap σ.injective (fun _ _ => mem_univ _) (mem_univ x)
  have m : σ^[j%a] x ∉ slab x := by rw [k.iterate_mod_apply]; exact u
  have w : sideR n/8 ≤ |(S s n ω x.val (j%a) 0:ℝ)| :=
    le_of_not_ge fun d => m (mem_filter.mpr ⟨mem_univ _,_,slab_code x _ d⟩)
  have long : Long (box s n ω) x.val (j%a-1) :=
    (long_physical ..).mp ((long_iff σ.injective (fun _ _ => mem_univ _)
      (mem_univ x) _).mpr ((Nat.sub_le ..).trans_lt (Nat.mod_lt _ p)))
  have g : siteTerm s n (j%a-1) (j%a) x.val ω ≤ rootMax s n M x.val ω :=
    le_sup' (fun i => siteTerm s n (i-1) i x.val ω)
      (mem_range.mpr (Nat.lt_succ_of_le ((Nat.mod_le ..).trans h)))
  rw [siteTerm,ite_eq_left long,timeSq] at g
  have z := pow_le_pow_left₀ (div_nonneg (sideR_pos _).le (by norm_num)) w 2
  rw [sq_abs] at z
  linarith only [g,z]


end Gap.Wind

end PD3
