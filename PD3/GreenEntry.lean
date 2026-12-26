module

public import PD3.InsertPin

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}

/-- Green kernel with both indices extended by zero on the boundary. -/
def entry (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (x z : S) :=
  green c p P (fun y => ind (y = z)) x

theorem entry_pin (h : Grounded c p P) (hz : z ∈ P) (x : S) :
    entry c p P x z = 0 := by
  suffices green c p P (fun y => ind (y = z)) = 0 from congrFun this x
  apply h.injective
  rw [green_eq h,map_zero]
  funext y
  by_cases e : y = z
  · simp [e,hz]
  simp [e]

/-- Adding a pin gives an entire column of the Dirichlet inverse. -/
theorem entry_insert (h : Grounded c p P) (hz : z ∉ P) (x : S) :
    clearProb c p P * entry c p P x z =
      clearProb c p (insert z P) * hit c p (insert z P) z x := by
  have d := h.enlarge (subset_insert z P)
  suffices clearProb c p P • green c p P (fun y => ind (y = z)) =
      clearProb c p (insert z P) • hit c p (insert z P) z from congrFun this x
  apply h.injective
  rw [map_smul,map_smul,green_eq h]
  funext y
  simp only [operator,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul]
  by_cases e : y = z
  · subst y
    simp only [hz,↓reduceIte,hit_pin d z (mem_insert_self _ _),ind_true trivial,mul_one,
      mul_sub,first_return h hz,← alone_diff c p hz]
    ring
  by_cases a : y ∈ P
  · simp [a,hit_pin d z (mem_insert_of_mem a),e]
  have b : y ∉ insert z P := by simp [e,a]
  rw [ite_eq_right a,ite_eq_right a,ind_false e,← hit_free c p z b]
  ring

theorem alone_eq (h : Grounded c p P) (z : S) :
    alone c p P z = clearProb c p P * (entry c p P z z - ind (z ∉ P)) := by
  by_cases a : z ∈ P
  · have e (w : G → Bool) : z ∉ dead (c.perm w) P := disjoint_left.mp (dead_disjoint _ _) a
    simp [alone,Law.prob,e,entry_pin h a,a]
  rw [← alone_diff c p a,mul_sub,entry_insert h a,hit_pin (h.enlarge (subset_insert z P)) z
    (mem_insert_self _ _),ind_true rfl,ind_true a,mul_one,mul_one]


end Current

end PD3
