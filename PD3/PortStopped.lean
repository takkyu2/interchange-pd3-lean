module

public import PD3.PortEffort
public import PD3.ActualScatter

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

open Wind CurrentBand Slots MeshLift
set_option synthInstance.maxSize 512
variable {n m h : ℕ} {s q t ρ M : ℝ}

open Current
variable {d : Fin 3} {o : draw n s m} {l l' : List (Indices 3 n s m)}

def fog (r B : ℕ) (p : ℝ) (l : List (Indices 3 n s m)) (o : draw n s m) :=
  shield (tor n) (table n s m) l (32*s/p) (chance s m) (B^r) o.1 o.2.1 o.2.2

def stage (B r : ℕ) (p M : ℝ) (l : List (Indices 3 n s m)) (o : draw n s m) :=
  light B p l o ∧
    navigable (world n) B (Gap.level B n) (testLevel n) (B^r) (fog r B p l o) ∧
    ∀ y, weight (table n s m) o.2.1 y ≤ M

def payoff (B r k : ℕ) (p M : ℝ) (l : List (Indices 3 n s m)) (d : Fin 3)
    (o : draw n s m) :=
  2 * sumW (table n s m) o.2.1 2 +
  32 * effort (world n) B (testLevel n) r k (lastLevel n) (fineLevel n) (32*s/p) M p
    (table n s m) o.2.1 o.2.2 (obstacles p l o) (fog r B p l o) (sceneFlow d o)

theorem payoff_nn (B r k : ℕ) (hs : 0 < s) (hp : 0 < p) (mn : 0 ≤ M)
    (l : List (Indices 3 n s m)) (d : Fin 3) (o : draw n s m) :
    0 ≤ payoff B r k p M l d o :=
  add_nonneg (mul_nonneg (by norm_num) (by unfold sumW; positivity))
    (mul_nonneg (by norm_num) (effort_nn _ _ _ _ _ _ _ (by positivity) mn hp ..))

theorem stopped_upper (g : RangeOK B (side n) (Gap.level B n)) (a : Ample B)
    (m₀ : testLevel n+r+7 ≤ Gap.level B n) (b : 16 ≤ B^r)
    (n₀ : 3 ≤ n) (end₀ : Tent.RangeEnd (side n) (lastLevel n)) (c : 2*tariff B ≤ 2^k)
    (hs : 0 < s) (hp : 0 < p) (half : p ≤ 1/2) (hq : 0 ≤ chance s m)
    (ord : (table n s m).order = l ++ l') (v : stage B r p M l o)
    (z : 0 < (joint (Flags.rates p o.2.1)).mass o.2.2) (d : Fin 3) :
    referenceMean (table n s m) (direction d) p o ≤ payoff B r k p M l d o := by
  obtain ⟨x,hx⟩ : o.1.Nonempty := by
    by_contra! u
    obtain ⟨y,hy⟩ := v.1.2 ((world n).proj 0)
    have e := (clear_site hy.1).1
    simp [u,face,Live] at e
  let D := Probe.mk (table n s m) (Flags.rates p o.2.1) o.1 ∅ x o.2.2
  have u : insert D.x D.A = o.1 := insert_eq_of_mem hx
  have y : D.P = face (table n s m).circuit.first o.1 := congrArg (face _) u
  have t : Thin D o.2.1 p := ⟨z,rfl,hp,half⟩
  have e : 0 ≤ 32*s/p := by positivity
  have edges (i) : D.C.edge i ∈ (tor n).edges := mem_image.mpr ⟨i.2.1,mem_univ _,rfl⟩
  have b₁ : barriers D (tor n) l (32*s/p) o.2.1 = obstacles p l o := by
    rw [barriers,u]; rfl
  have b₂ : canopy D (tor n) l (32*s/p) (chance s m) (B^r) o.2.1 = fog r B p l o := by
    rw [canopy,u]; rfl
  have f : D.current (direction d) = sceneFlow d o := by
    change (Rewind.board o.1 ∅ x o.2.2).current (direction d) = _
    rw [← field_sample,insert_eq_of_mem hx]
    rfl
  obtain ⟨ψ,η,hψ,hη⟩ := plan (world n) D g m₀ b (l := l) (K := 32*s/p)
    (h := o.2.1) (q := chance s m) (by rw [b₁]; exact v.1) (by rw [b₂]; exact v.2.1)
  have sec := sectioned_table n₀ d D rfl
  have w := adjusted_bound (world n) D g a m₀ b hq edges hη sec hψ c (top_fine n)
    end₀ t v.2.2 e ord
  rw [b₁,b₂,f] at w
  have m := reference_cost D t sec.1
  rw [y] at m
  refine m.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by rw [← mul_assoc]; norm_num; rfl)

end Conduct
end Gap

end PD3
