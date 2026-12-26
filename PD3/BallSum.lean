module

public import PD3.TentMass

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Tent

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N J j k r R : ℕ} (C : Chart 3 N G)

open Moving

theorem ball_image (u : Coord 3) (r : ℕ) :
    ball G (C.proj u) r = (box r).image (fun v => C.proj (u+v)) := by
  ext y
  rw [mem_ball,mem_image]
  constructor
  · intro p
    obtain ⟨v,rfl,h⟩ := C.lift u _ p
    refine ⟨v-u,in_cube.mpr ?_,by simp⟩
    simpa [sub_eq_add_neg] using h.translate (-u)
  rintro ⟨v,e,rfl⟩
  exact C.project (box_close e _)

theorem ball_sum (u : Coord 3) (f : X → ℝ) (p : 2*r < N) :
    ∑ y ∈ ball G (C.proj u) r, f y = ∑ v ∈ box r, f (C.proj (u+v)) := by
  rw [ball_image C,sum_image (box_inj C p u)]

include C in
theorem exact_card (x : X) (p : 2*r < N) : (ball G x r).card = (2*r+1)^3 := by
  have h := ball_sum C (C.root x) (fun _ => 1) p
  simp only [C.repr,sum_const,nsmul_eq_mul,mul_one,box_card] at h
  exact_mod_cast h

omit [DecidableEq X] in
theorem layer_total (x : X) (r : ℕ) (f : X → ℝ) :
    ∑ y, layer G r x y * f y = ∑ y ∈ ball G x r, f y := by
  simp [ball,layer,ind,sum_filter,ite_mul]

omit [DecidableEq X] in
theorem peak_total (x : X) (r : ℕ) (f : X → ℝ) :
    ∑ y, peak G r x y * f y = ∑ k ∈ range r, ∑ y ∈ ball G x k, f y := by
  simp_rw [peak_sum,sum_mul]
  rw [sum_comm]
  simp only [layer_total]

include C in
theorem peak_mass (x : X) (p : 2*(r-1) < N) :
    ∑ y, peak G r x y = mass r := by
  have h := peak_total (G := G) x r (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at h
  rw [h,mass]
  apply sum_congr rfl
  intro k hk
  rw [exact_card C _ (show 2*k < N by have := mem_range.mp hk; omega)]
  push_cast
  rfl

end Tent
end Gap

end PD3
