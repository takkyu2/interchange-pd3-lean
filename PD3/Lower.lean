module

public import PD3.LocalPatch
public import PD3.Reprice
public import PD3.VariationSum

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j r H : ℕ} (C : Chart 3 N G)


open Alarm Contact Parts Toth34.Route Current
variable {π : Equiv.Perm X} {P O : Finset X} {W : X → X → ℝ}
  {R : ℕ} {d : ℝ}

def neighbourhoods (C : Chart 3 N G) (B J r H R : ℕ)
    (O : Finset X) (π : Equiv.Perm X) (P : Finset X) :=
  ∀ a ∈ P, Frequent G r H (red C B J R (O ∪ inputs π P a))

def ReadyEdges (G : Ground X) (W : X → X → ℝ) (O : Finset X) (d : ℝ) :=
  ∀ e ∈ G.edges, e.x ∉ O → e.y ∉ O → d ≤ W e.x e.y

theorem local_cross (g : RangeOK B N J) (a : Ample B)
    (k : j ≤ J) (w : 2*r+16 ≤ B^j) (b : 16 ≤ R) (c : Centered C)
    (s : 16*r ≤ N) (n : P.Nonempty) (t : dead π P ⊆ O)
    (f : neighbourhoods C B J r H R O π P)
    {u : Coord 3} (l : Close (N/8) 0 u) :
    ∃ e ∈ G.edges, G.dist (C.proj u) e.x ≤ radius B j r R ∧ e.x ∉ O ∧ e.y ∉ O ∧
      different π P e.x e.y := by
  obtain ⟨z,hz⟩ := n
  obtain ⟨x,y,hx,h,y',u'⟩ := clear_near C g c s l (f z hz)
  obtain ⟨my,_⟩ := not_or.mp (mt mem_union.mpr u')
  obtain ⟨i,hi,v⟩ := owner (show y ∈ space π P from mem_compl.mpr (fun k => my (t k)))
  obtain ⟨x₂,y₂,t₂,h₂,y₂',u₂'⟩ := clear_near C g c s l (f i hi)
  obtain ⟨m₂,q⟩ := not_or.mp (mt mem_union.mpr u₂')
  let F := fun z => ind (z ∈ inputs π P i)
  by_contra! bad
  have flat : Grid.charge G O F (C.proj u) (radius B j r R) = 0 := by
    refine sum_eq_zero fun e he => ?_
    by_cases loc : G.dist (C.proj u) e.x ≤ radius B j r R
    case neg => rw [ind_false loc,zero_mul]
    rw [Bond.cost]
    split
    case isFalse => rw [mul_zero]
    next free =>
      have diff := bad e he loc free.1 free.2
      have z : e.x ∈ inputs π P i ↔ e.y ∈ inputs π P i := by
        constructor
        · exact fun hx => of_not_not fun hy => diff ((diff_iff hi hx).mpr
            (mem_sdiff.mpr ⟨mem_compl.mpr (fun r => free.2 (t r)),hy⟩))
        exact fun hy => of_not_not fun hx => diff ((different_flip ..).mpr
          ((diff_iff hi hy).mpr (mem_sdiff.mpr ⟨mem_compl.mpr (fun r => free.1 (t r)),hx⟩)))
      simp only [F,z,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
  have a' := flat_local C F g a k w b hx (red_free C subset_union_left h) y' my flat
  have z' := flat_local C F g a k w b t₂ (red_free C subset_union_left h₂) y₂' m₂ flat
  have j := a'.trans z'.symm
  rw [show F y = 1 from ind_true v,show F y₂ = 0 from ind_false q] at j
  exact one_ne_zero j

def minRate (B j r R : ℕ) (d : ℝ) :=
  d / (512*((2*radius B j r R+1:ℕ):ℝ)^3)

theorem rate_pos (B j r R : ℕ) (e : 0 < d) : 0 < minRate B j r R d := by
  unfold minRate
  positivity

theorem lower_total (g : RangeOK B N J) (a : Ample B)
    (k : j ≤ J) (w : 2*r+16 ≤ B^j) (b : 16 ≤ R) (c : Centered C)
    (s : 16*r ≤ N) (n : P.Nonempty) (t : dead π P ⊆ O)
    (f : neighbourhoods C B J r H R O π P)
    (e : Network W) (ed : ReadyEdges G W O d) (p : 0 ≤ d) :
    minRate B j r R d * vol X ≤ total W π P := by
  let v z := ∑ y, cross W π P z y
  have m := e.cuts π P
  have d₀ z : 0 ≤ v z := (m.paid ..).1
  let A := radius B j r R
  have h x (hx : x ∈ core C) : d ≤ toll G A v x := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,l,i,o,y⟩ := local_cross C g a k w b c s n t f (in_cube.mp hu)
    have z' : d ≤ v z.x := by
      refine le_trans ?_ (single_le_sum (f := fun y => cross W π P z.x y)
        (fun _ _ => m.1 ..) (mem_univ z.y))
      rw [cross,ind_true y,one_mul]
      exact ed z hz i o
    rw [C.symm] at l
    refine z'.trans (le_trans ?_ (single_le_sum
      (f := fun a => ind (G.dist a (C.proj u) ≤ A) * v a)
      (fun _ _ => mul_nonneg (ind_mem _).1 (d₀ _)) (mem_univ z.x)))
    rw [ind_true l,one_mul]
  have l : 0 < N := lt_of_lt_of_le (by exact pow_pos (by linarith [g.base] : 0 < B) J) g.large
  have y := (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => sum_nonneg (fun _ _ => mul_nonneg (ind_mem _).1 (d₀ _)))).trans
    (toll_bound C A v d₀))
  rw [sum_const,nsmul_eq_mul] at y
  rw [minRate,div_mul_eq_mul_div,div_le_iff₀ (by positivity),all_cross]
  exact (mul_le_mul_of_nonneg_left (inside_large C l) p).trans
    (by change _ ≤ (∑ z, v z)*(512*((2*A+1:ℕ):ℝ)^3); linarith only [y])

end Gap

end PD3
