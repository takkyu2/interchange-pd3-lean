module

public import PD3.Atlas

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Canopy

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j k r R : ℕ} (C : Chart 3 N G)


def raw (B R j : ℕ) (a : X) :=
  if j = 0 then
    (ball G a (3*width B R j)).biUnion fun y => powersetCard 6 (ball G y 16)
  else
    (ball G a (2*width B R j)).biUnion fun x =>
      (inspect C B R j x).biUnion (C.witnesses B j)

def merge (S : Finset (Finset X)) :=
  (S ×ˢ S).image fun z => z.1 ∪ z.2

/-- A scale-j failure is either a chart witness at that scale or two
well separated failures at the previous scale. -/
def catalog (B R : ℕ) : ℕ → X → Finset (Finset X)
  | 0,a => (raw C B R 0 a).filter (Shape G B R 0 a)
  | k+1,a => (raw C B R (k+1) a ∪
      merge ((neighbors C B R k a).biUnion (catalog B R k))).filter
        (Shape G B R (k+1) a)

theorem catalog_shape {a : X} {T : Finset X} (h : T ∈ catalog C B R j a) :
    Shape G B R j a T := by
  cases j <;> rw [catalog] at h <;> exact (mem_filter.mp h).2

theorem raw_catalog {a : X} {T : Finset X}
    (h : T ∈ raw C B R j a) (s : Shape G B R j a T) : T ∈ catalog C B R j a := by
  cases j with
  | zero => exact mem_filter.mpr ⟨h,s⟩
  | succ k => rw [catalog]; exact mem_filter.mpr ⟨mem_union_left _ h,s⟩

theorem shadow_catalog (g : RangeOK B N J) (hj : j ≤ J) (r : 0 < R) {a x : X}
    (d : G.dist a x ≤ 2*width B R j) {O : Finset X} (f : shadow C B R j x O) :
    ∃ T ∈ catalog C B R j a, T ⊆ O := by
  obtain ⟨u,m,T,t,o⟩ := f
  obtain ⟨l,c,s⟩ := Chart.witness_shape g hj t
  have b : 0 < B := by linarith [g.base]
  have e := inspect_distance C b r m
  have k := C.triangle d (le_refl (G.dist x (C.proj (loc B j u))))
  refine ⟨T,raw_catalog C ?_ ⟨c,s,?_⟩,o⟩
  · rw [raw]
    split
    next a' =>
      refine mem_biUnion.mpr ⟨C.proj (loc B j u),mem_ball.mpr (by omega),
        mem_powersetCard.mpr ⟨?_,by simpa [a'] using c⟩⟩
      intro y hy
      apply mem_ball.mpr
      have v := l _ hy
      rw [a',pow_zero,mul_one] at v
      rwa [a']
    exact mem_biUnion.mpr ⟨x,mem_ball.mpr d,mem_biUnion.mpr ⟨u,m,t⟩⟩
  intro y hy
  exact mem_ball.mpr ((C.triangle k (l y hy)).trans (by omega))

include C in
theorem combine_shape {a x y u v : X} {U V : Finset X}
    (h : 100000 ≤ B) (dx : G.dist a x ≤ 2*width B R (j+1))
    (dy : G.dist a y ≤ 2*width B R (j+1)) (d : G.dist x y = 30*width B R j)
    (p : G.dist u x ≤ width B R j) (q : G.dist v y ≤ width B R j)
    (r : 0 < R) (cu : Shape G B R j u U) (cv : Shape G B R j v V) :
    Shape G B R (j+1) a (U ∪ V) := by
  have t {z w : X} {W : Finset X} (b : G.dist w z ≤ width B R j)
      (c : Shape G B R j w W) {m} (hm : m ∈ W) :
      G.dist z m ≤ 5*width B R j :=
    (C.across b (mem_ball.mp (c.2.2 hm))).trans (by omega)
  have f : ∀ l ∈ U, ∀ m ∈ V, 2*B^j < G.dist l m := by
    intro l hl m hm
    have b := t p cu hl
    have k := t q cv hm
    rw [C.symm] at k
    have a := C.triangle (C.triangle b (le_refl (G.dist l m))) k
    have := pow_le_width (B := B) r j
    have w := width_pos (show 0 < B by omega) r j
    omega
  obtain ⟨k,s⟩ := C.join (by omega) cu.2.1 cv.2.1 cu.1 cv.1 f
  refine ⟨k,s,?_⟩
  intro l hl
  have := grow_width h R j
  apply mem_ball.mpr
  rcases mem_union.mp hl with b|b
  · exact (C.triangle dx (t p cu b)).trans (by omega)
  exact (C.triangle dy (t q cv b)).trans (by omega)

theorem combine_catalog (h : 100000 ≤ B) (r : 0 < R) {a x y : X}
    (dx : G.dist a x ≤ 2*width B R (j+1)) (dy : G.dist a y ≤ 2*width B R (j+1))
    (d : G.dist x y = 30*width B R j) {O : Finset X}
    (f : ∀ u, G.dist u x ≤ width B R j → ∃ U ∈ catalog C B R j u, U ⊆ O)
    (g : ∀ v, G.dist v y ≤ width B R j → ∃ V ∈ catalog C B R j v, V ⊆ O) :
    ∃ W ∈ catalog C B R (j+1) a, W ⊆ O := by
  obtain ⟨u,hu,p⟩ := near_neighbor C (by omega) r dx
  obtain ⟨v,hv,q⟩ := near_neighbor C (by omega) r dy
  obtain ⟨U,hU,oU⟩ := f u p
  obtain ⟨V,hV,oV⟩ := g v q
  refine ⟨U ∪ V,?_,union_subset oU oV⟩
  rw [catalog]
  refine mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr ⟨(U,V),
    mem_product.mpr ⟨mem_biUnion.mpr ⟨u,hu,hU⟩,mem_biUnion.mpr ⟨v,hv,hV⟩⟩,rfl⟩),?_⟩
  exact combine_shape C h dx dy d p q r (catalog_shape C hU) (catalog_shape C hV)

end Canopy
end Gap

end PD3
