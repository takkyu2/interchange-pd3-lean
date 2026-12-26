module

public import PD3.PoolWindow
public import PD3.ResolPair

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Pool

open Toth34 Toth34.Readers
variable {I J V : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  [Fintype V] (p : I → Law V) {e : J → I}

omit [Fintype J] in
theorem coord_hits (h : Injective e) (w : J → V) (s : Finset J) :
    (joint p).E (fun x => ∏ j ∈ s, ind (x (e j) = w j)) =
      ∏ j ∈ s, (p (e j)).mass (w j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s u ih =>
    simp only [prod_insert u]
    rw [joint_force p (e j) (w j) (fun x => ∏ i ∈ s, ind (x (e i) = w i)),← ih]
    refine congrArg ((p (e j)).mass (w j) * ·) ((joint p).congr fun x => prod_congr rfl ?_)
    intro i hi
    rw [update_of_ne (fun v => u (h v ▸ hi) : e i ≠ e j)]

theorem select_bits (h : Injective e) (f : (J → V) → ℝ) :
    (joint p).E (fun x => f (x ∘ e)) = (joint (p ∘ e)).E f := by
  have l : (joint p).image (fun x => x ∘ e) = joint (p ∘ e) := by
    apply Law.ext
    intro y
    refine Eq.trans ((joint p).congr ?_) (coord_hits p h y univ)
    intro x
    by_cases u : x ∘ e = y
    · subst y
      simp
    have v : ∃ i, x (e i) ≠ y i := by by_contra! z; exact u (funext z)
    obtain ⟨i,v⟩ := v
    rw [ind_false u,prod_eq_zero (mem_univ i) (ind_false v)]
  rw [← l,Law.image_E]

open Current.Resol
def read (e : J → I) (x : Environment I) : Environment J := (x.1 ∘ e, x.2 ∘ e)

theorem read_law (h : Injective e) (q r : ℝ) (f : Environment J → ℝ) :
    (ensemble I q r).E (fun x => f (read e x)) = (ensemble J q r).E f := by
  rw [ensemble_E,ensemble_E]
  unfold Flags.marks
  refine Eq.trans ?_ (select_bits (fun _ : I => Law.coin (q/r)) h
    (fun g => (joint (Flags.rates r g)).E fun w => f (g,w)))
  exact (joint _).congr fun y => select_bits (Flags.rates r y) h (fun w => f (y ∘ e,w))

theorem read_pair {K : Type} [Fintype K] [DecidableEq K] {d : K → I}
    (h : Injective e) (l : Injective d) (r₀ : ∀ i j, e i ≠ d j)
    (q r : ℝ) (f : Environment J → ℝ) (g : Environment K → ℝ) :
    (ensemble I q r).E (fun x => f (read e x)*g (read d x)) =
      (ensemble J q r).E f * (ensemble K q r).E g := by
  let A := univ.image e
  have a (x y : Environment I) : read e (patch A x y) = read e x := by
    have m (i) : e i ∈ A := mem_image_of_mem _ (mem_univ _)
    exact Prod.ext (funext fun i => by simp [read,patch,blend,m])
      (funext fun i => by simp [read,patch,blend,m])
  have b (x y : Environment I) : read d (patch A x y) = read d y := by
    have m (i) : d i ∉ A := fun v => by
      obtain ⟨j,_,w⟩ := mem_image.mp v
      exact r₀ j i w
    exact Prod.ext (funext fun i => by simp [read,patch,blend,m])
      (funext fun i => by simp [read,patch,blend,m])
  rw [← patch_preserves q r A]
  simp only [a,b,Law.const_mul,Law.mul_const,read_law h q r f,read_law l q r g]

end Gap.Pool

end PD3
