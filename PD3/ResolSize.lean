module

public import PD3.ResolFlash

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

section
variable (C : Chart 3 N G) {T : ℕ} (d : 0 < T)
include C d
omit [Fintype I] [DecidableEq I] [DecidableEq X] in
theorem one_adjusted {f : I → ℝ} (a : D.Axial G N f) (j : T ≤ N) (x : X) :
    ∃ η F : X → X → ℝ, tame G (37/T^3) η ∧
      ∀ i z, f i * (Tent.weight G T x (D.C.edge i).x - η (D.C.edge i).x z) =
        F z (D.C.edge i).y - F z (D.C.edge i).x := by
  obtain ⟨u,g,w,b,e⟩ := a
  let φ := Tent.weight G T x
  refine ⟨fun y z => φ y - φ z * g y z,fun z y => φ z * u z y, ⟨?_,?_⟩,?_⟩
  · intro z
    simp [w]
  · intro y t z
    have l : |φ z| ≤ (N:ℝ)/T^3 := by
      rw [abs_of_nonneg (Tent.weight_bound d x z).1]
      refine (Tent.weight_bound d x z).2.trans ?_
      calc
        _ = (T:ℝ)/T^3 := by field_simp
        _ ≤ _ := by gcongr
    have q := mul_le_mul_of_nonneg_right l (abs_nonneg (g y z - g t z))
    rw [div_mul_eq_mul_div] at q
    have o := abs_sub (φ y - φ t) (φ z * (g y z - g t z))
    rw [abs_mul] at o
    rw [show φ y - φ z*g y z - (φ t - φ z*g t z) =
      φ y - φ t - φ z*(g y z - g t z) by ring]
    apply o.trans
    apply (add_le_add (weight_distance C d x le_rfl)
      (q.trans (div_le_div_of_nonneg_right (b y t z) (by positivity)))).trans_eq
    ring
  intro i z
  change f i * (φ _ - (φ _ - _)) = _
  rw [sub_sub_cancel,mul_left_comm,e,mul_sub]
end

namespace Window

variable {D} {D' : Probe I X} {h' : I → Bool} {β ε : ℝ} {x y z : I × X}
  {f : I → ℝ} {T : ℕ}
  (v : D.Window G l h K low) (C : Chart 3 N G) (p : 0 < β)
include v

include C p
theorem flash_bound (a : D.Axial G N f) (b : ∀ i, |f i| ≤ 1)
    (d : 0 < T) (j : T ≤ N) (x : X) (q : z ∈ D.events h) :
    |D.flash h β f (Tent.weight G T x) z| ≤ (37/(T:ℝ)^3) * (β⁻¹+1) := by
  obtain ⟨η,u,r,k⟩ := D.one_adjusted C d a j x
  rw [v.flash_gauge β f _ u k z p.le,flash]
  let M := (37/(T:ℝ)^3) * (β⁻¹+1)
  have m (y : I × X) (w : I → Bool) (hw : 0 < (joint D.p).mass w)
      (t : (D.C.edge y.1).Touch y.2) :
      |η (D.C.edge y.1).x z.2| * D.jump h β (D.bare.perm w y) z ≤ M := by
    let i := D.bare.perm w y
    have h₁ : G.dist (D.C.edge y.1).x z.2 ≤ G.dist i.2 z.2 + 1 := by
      have e := G.step z.2 _ (v.edges y.1)
      rw [C.symm _ z.2,C.symm i.2]
      rcases v.motion hw y with s|⟨_,s⟩
      · change y.2 = i.2 at s
        rcases t with t|t <;> rw [← s,t] <;> omega
      change (_ ∧ i.2 = _) ∨ (_ ∧ i.2 = _) at s
      rcases s with ⟨_,s⟩|⟨_,s⟩ <;> rw [s] <;> omega
    have h₂ := r.2 (D.C.edge y.1).x z.2 z.2
    rw [r.1,sub_zero] at h₂
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_left
      (show (G.dist (D.C.edge y.1).x z.2:ℝ) ≤ (G.dist i.2 z.2:ℝ)+1 by exact_mod_cast h₁)
      (by positivity))
    apply (mul_le_mul_of_nonneg_right h₃ (v.jump_nn p i z)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (v.jump_lip C p q i) (by positivity)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun y _ =>
    v.ray_bound (fun y => η y z.2) (show 0 ≤ M by unfold M; positivity) p b (m y)).trans ?_)
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by positivity) (v.jump_sum p z)


theorem flash_far (b : ∀ i, |f i| ≤ 1) (d : 0 < T) (a : X)
    (q : z ∈ D.events h) (t : tight β ε H) (k : T+H < G.dist a z.2) :
    |D.flash h β f (Tent.weight G T a) z| ≤ (1 + K) * vol X * ε := by
  have s (x : I × X) (u : x ∈ D.events h) :
      |D.ray h β f (Tent.weight G T a) z x| ≤ ε := by
    rcases le_or_gt H (G.dist z.2 x.2) with j|j
    · exact v.ray_far C p d b q a t u j
    have n (e : (D.C.edge x.1).Touch x.2) : Tent.weight G T a (D.C.edge x.1).x = 0 := by
      apply Tent.weight_off
      have b₁ := C.triangle (le_refl (G.dist a x.2)) ((C.symm ..).trans_le j.le)
      have b₂ := G.step a _ (v.edges x.1)
      rcases e with l|l <;> rw [l] at b₁ <;> omega
    refine (v.ray_bound (Tent.weight G T a) le_rfl p b (fun w _ e => ?_)).trans ?_
    · rw [n e,abs_zero,zero_mul]
    rw [mul_zero]
    exact t.1
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_card_nsmul _ _ _ s).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right v.event_volume t.1


end Window
end Probe
end Gap

end PD3
