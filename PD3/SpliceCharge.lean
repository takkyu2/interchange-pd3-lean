module

public import PD3.Splice

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Route Current
namespace Splice

variable {S : Type} [DecidableEq S] [Fintype S]
  {π τ : Equiv.Perm S} {P : Finset S} {a b x y : S} {i j k r : ℕ}

theorem live_iterate (e : Live π P a) (k : ℕ) : Live π P (π^[k] a) := by
  induction k with
  | zero => exact e
  | succ k ih => rw [iterate_succ_apply',live_iff]; exact ih

theorem tip_perm (π : Equiv.Perm S) (P : Finset S) :
    Set.BijOn (Current.tip π P) ↑P ↑P := by
  have h : Set.MapsTo (Current.tip π P) ↑P ↑P :=
    fun _ e => tip_pin (pin_live π e)
  have i : Set.InjOn (Current.tip π P) ↑P := fun _ e _ f => tip_inj e f
  refine ⟨h,i,?_⟩
  have e : P.image (Current.tip π P) = P :=
    eq_of_subset_of_card_le (image_subset_iff.mpr h) (card_image_of_injOn i).ge
  intro x hx
  exact mem_image.mp (e.symm ▸ (show x ∈ P from hx) : x ∈ P.image (Current.tip π P))

variable {Y : Type*} [AddCommGroup Y]

def paid (π : Equiv.Perm S) (g : S → Y) (a : S) (k : ℕ) :=
  ∑ l ∈ range k, g (π^[l] a)

def reward (π : Equiv.Perm S) (P : Finset S) (g : S → Y) (a : S) :=
  paid π g a (lag π P a+1)

omit [Fintype S] in
theorem suffix_safe (ha : a ∈ P) (hb : b ∈ P) (d : a ≠ b)
    (i₀ : i ≤ lag π P a) (hk : j+k+1 ≤ lag π P b) :
    π^[j+k+1] b ≠ π^[i] a ∧ π^[j+k+1] b ≠ π^[j] b :=
  ⟨no_cross hb ha d.symm hk i₀,(before_ne hb (by omega) hk).symm⟩

namespace Cut

variable (c : Cut π τ P a b i j)
include c

theorem preserves : dead π P = dead τ P := by
  apply Subset.antisymm
  · exact c.flip.keeps_dead (live_iterate (pin_live π c.ha) i) (live_iterate (pin_live π c.hb) j)
  exact c.reverse.flip.keeps_dead (live_iterate (pin_live τ c.ha) i)
    (live_iterate (pin_live τ c.hb) j)

/-- Charges are indexed by the receiving pin. When the two switched
rows may themselves change, their charges are included in the prefixes. -/
theorem difference {g f : S → Y}
    (h : ∀ z, z ≠ π^[i] a → z ≠ π^[j] b → f z = g z) :
    reward τ P f a - reward π P g b =
      paid τ f a (i+1) - paid π g b (j+1) := by
  have e : lag τ P a + 1 = i+1+(lag π P b-j) := by
    have := c.length_eq; have := c.jb; omega
  have d : lag π P b + 1 = j+1+(lag π P b-j) := by have := c.jb; omega
  unfold reward paid
  rw [e,d,sum_range_add _ (i+1) (lag π P b-j),sum_range_add _ (j+1) (lag π P b-j)]
  have y : ∑ x ∈ range (lag π P b-j), f (τ^[i+1+x] a) =
      ∑ x ∈ range (lag π P b-j), g (π^[j+1+x] b) := by
    apply sum_congr rfl
    intro x hx
    have := mem_range.mp hx
    have k : j+x+1 ≤ lag π P b := by omega
    have z := suffix_safe c.ha c.hb c.ne c.ia k
    rw [show i+1+x = i+x+1 by omega,show j+1+x = j+x+1 by omega,
      c.back (by omega),h _ z.1 z.2]
  rw [y,add_sub_add_right_eq_sub]

theorem reward_rest {g f : S → Y} (hx : x ∈ P) (u : x ≠ a) (v : x ≠ b)
    (h : ∀ z, z ≠ π^[i] a → z ≠ π^[j] b → f z = g z) :
    reward τ P f x = reward π P g x := by
  have q := c.unchanged hx u v
  have y (k) (hk : k ≤ lag π P x) : τ^[k] x = π^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have d : k ≤ lag π P x := by omega
      rw [iterate_succ_apply',iterate_succ_apply',ih d,
        c.flip.rest _ (no_cross hx c.ha u d c.ia) (no_cross hx c.hb v d c.jb)]
  unfold reward paid
  rw [q.1]
  refine sum_congr rfl fun k hk => ?_
  have b := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [y k b,h _ (no_cross hx c.ha u b c.ia) (no_cross hx c.hb v b c.jb)]

end Cut

end Splice

end PD3
