module

public import PD3.PowerOmitted

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S : Type} [DecidableEq S] (P : Finset S) (f : S → ℝ) (e : ℕ)

def tuples := Fintype.piFinset (fun _ : Fin e => P)
def starts {e : ℕ} (v : Fin e → S) := univ.image v

theorem starts_small {e : ℕ} (v : Fin e → S) : (starts v).card ≤ e :=
  card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin])

theorem starts_sub {e : ℕ} {v : Fin e → S} (h : v ∈ tuples P e) : starts v ⊆ P :=
  image_subset_iff.mpr fun i _ => Fintype.mem_piFinset.mp h i

theorem restrict (x : S) :
    tuples (P.erase x) e = (tuples P e).filter fun v => x ∉ starts v := by
  ext v
  simp only [tuples,Fintype.mem_piFinset,mem_erase,mem_filter,starts,mem_image,mem_univ,true_and]
  exact ⟨fun h => ⟨fun i => (h i).2,fun ⟨i,a⟩ => (h i).1 a⟩,
    fun h i => ⟨fun a => h.2 ⟨i,a⟩,h.1 i⟩⟩

omit [DecidableEq S] in
theorem tuple_power :
    ∑ v ∈ tuples P e, ∏ i, f (v i) = (∑ x ∈ P, f x)^e := (Finset.sum_pow' P f e).symm

/-- Ordered products of e observed arcs. The last factor is precisely
the sum of all other arcs and may be averaged conditionally. -/
theorem interaction_eq :
    (∑ x ∈ P, ((∑ y ∈ P, f y)-f x)^e * f x) =
    ∑ v ∈ tuples P e, (∏ i, f (v i)) * ∑ x ∈ P \ starts v, f x := by
  have a (x) (k : x ∈ P) :
      ((∑ y ∈ P, f y)-f x)^e * f x =
      ∑ v ∈ tuples P e, if x ∉ starts v then (∏ i, f (v i))*f x else 0 := by
    rw [← sum_erase_eq_sub k,← tuple_power,restrict,sum_mul,sum_filter]
  rw [sum_congr rfl a,sum_comm]
  exact sum_congr rfl fun v _ => by
    rw [mul_sum,show P \ starts v = P.filter (· ∉ starts v) by ext; simp,sum_filter]

end Current.Moment

end PD3
