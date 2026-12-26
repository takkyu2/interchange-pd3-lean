module

public import PD3.CenterChart

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j r H : ℕ} (C : Chart 3 N G)


variable {R : ℕ} {O : Finset X} {u : Coord 3} {x y : X}

def radius (B j r R : ℕ) := 2*r + (R + 30000*B*B^j)

omit [DecidableEq X] in
theorem close_anchor (b : 100000 ≤ B) {z : Coord 3} (t : Close (B^j) u z) :
    Close (3000*B) (anchor B j z) (anchor B j u) := by
  have h : 0 < B^j := pow_pos (by omega) _
  apply compress h
  refine ((Grid.round h z).symm.tri t.symm).extend (Grid.round h u) ?_
  have a := Nat.mul_le_mul_left (B^j) (by omega : 3 ≤ 3000*B)
  omega

theorem flat_patch (f : X → ℝ) (b : 0 < B)
    (l : Close (2*r) u (C.root x)) {i : ℕ} (t : i ≤ j)
    (e : Grid.charge G O f (C.proj u) (radius B j r R) = 0) :
    fluct G B R O f x i = 0 := by
  have v : G.dist (C.proj u) x ≤ 2*r := by simpa [C.repr] using C.project l
  have k : patch G B R O f x i ≤ 0 := (C.charge_le O f v
    (show 2*r+(R+30000*B*B^i) ≤ radius B j r R from
      Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right b t)) _) _)).trans_eq e
  rw [fluct,Real.sqrt_eq_zero_of_nonpos k,mul_zero,mul_zero]

theorem flat_local (f : X → ℝ) (g : RangeOK B N J) (a : Ample B)
    (k : j ≤ J) (w : 2*r+16 ≤ B^j) (b : 16 ≤ R)
    (l : Close (2*r) u (C.root x)) (h : ¬C.irregular B J R O x)
    (d : G.dist x y ≤ 16) (m : y ∉ O)
    (e : Grid.charge G O f (C.proj u) (radius B j r R) = 0) :
    f y = C.value B O f j (anchor B j u) := by
  obtain ⟨z,eq,t⟩ := C.near d
  have q := t.mono b
  have p : 0 < B := by linarith [g.base]
  have y₀ : C.proj z ∉ O := eq.symm ▸ m
  have r₀ (i : ℕ) (v : i ≤ j) :
      f y = C.value B O f i (anchor B i z) := by
    induction i with
    | zero => simp [anchor,Chart.value,C.pick_free _ y₀,eq]
    | succ i ih =>
      have n := C.transfer f g a le_rfl (by decide) (show i ≤ J by omega) h q
      rw [flat_patch C f p l (by omega : i ≤ j) e] at n
      exact (ih (by omega)).trans (sub_eq_zero.mp (abs_nonpos_iff.mp n))
  have s := C.compare_anchor f g a le_rfl (by decide) k h q (close_anchor g.base (l.extend t w))
  rw [flat_patch C f p l le_rfl e] at s
  exact (r₀ j le_rfl).trans (sub_eq_zero.mp (abs_nonpos_iff.mp s))

open Alarm

theorem clear_near (g : RangeOK B N J) (c : Centered C)
    (s : 16*r ≤ N) (l : Close (N/8) 0 u) {A : Finset X}
    (w : Frequent G r H (red C B J R A)) :
    ∃ x y, Close (2*r) u (C.root x) ∧ ¬red C B J R A x ∧ G.dist x y ≤ 16 ∧ y ∉ A := by
  have p := g.atScale (Nat.zero_le _)
  rw [pow_zero,mul_one] at p
  obtain ⟨x,hx,_,n⟩ := w _ (wide_ray C u (by omega)) _ (ray_start C u r)
  obtain ⟨y,hy,d⟩ := green_site C g n
  exact ⟨x,y,ray_close C c u l s hx,n,mem_ball.mp hy,d⟩

end Gap

end PD3
