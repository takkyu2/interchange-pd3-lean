module

public import PD3.LargeArc
public import Toth34.Moment

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Splice Two
namespace TraceArc
variable {X : Type} [Fintype X] [DecidableEq X]
  {π τ : Equiv.Perm X} {f : X → X → ℝ} {x y : X} {i j t k r h : ℕ}

theorem many (p : ∀ x y, |f x y| ≤ 1) (q : Long π x (t-1))
    (g : 8*(h:ℝ) < |sumTo π f x t|) (w : 2*r < h)
    (a : i < h) (l : j < h) :
    Source f (π^[i] x) (π^[t-(j+h)] x) r h π := by
  have d : 8*h < t := by exact_mod_cast g.trans_le (pay_le p π x t)
  let v := t-(j+h)
  change Source f (π^[i] x) (π^[v] x) r h π
  have z : i+2*r < v := by unfold v; omega
  have m : v+2*r < t := by unfold v; omega
  obtain ⟨u,b⟩ := separated q z m
  refine ⟨u,⟨v-i,by rw [← iterate_add_apply,Nat.sub_add_cancel (by omega)]⟩,?_⟩
  rw [row,reward,b]
  change 5*(h:ℝ) < |sumTo π f (π^[i] x) (v-i)|
  have e := pay_add π f x v (j+h)
  rw [show v+(j+h)=t by unfold v; omega] at e
  have y := pay_add π f x i (v-i)
  rw [Nat.add_sub_of_le (by omega : i ≤ v)] at y
  rw [e,y] at g
  have f₁ := pay_le p π x i
  have f₂ := pay_le p π (π^[v] x) (j+h)
  rw [Nat.cast_add] at f₂
  linarith only [g,f₁,f₂,Nat.cast_lt (α := ℝ) |>.mpr a,Nat.cast_lt (α := ℝ) |>.mpr l,
    abs_add_le (sumTo π f x i) (sumTo π f (π^[i] x) (v-i)),abs_add_le
      (sumTo π f x i + sumTo π f (π^[i] x) (v-i)) (sumTo π f (π^[v] x) (j+h))]

omit [Fintype X] in
theorem map_count (q : Long π x (t-1))
    (b : ℕ → ℕ) (u : ∀ i < h, b i < t)
    (v : ∀ i < h, ∀ j < h, b i = b j → i = j) :
    ((range h).image (fun i => π^[b i] x)).card = h := by
  rw [card_image_of_injOn,card_range]
  intro i a j d e
  have a' := mem_range.mp a
  have d' := mem_range.mp d
  rcases lt_trichotomy (b i) (b j) with l|l|l
  · exact (simple_ne q l (u _ d') e).elim
  · exact v i a' j d' l
  exact (simple_ne q l (u _ a') e.symm).elim

theorem source_count (p : ∀ x y, |f x y| ≤ 1) (w : 2*r < h) (a : Big π f (8*h)) :
    h*h ≤ (univ.filter (fun u : X × X => Source f u.1 u.2 r h π)).card := by
  obtain ⟨x,t,q,g⟩ := a
  have d : 8*h < t := by exact_mod_cast g.trans_le (pay_le p π x t)
  let A := (range h).image (fun i => π^[i] x)
  let B := (range h).image (fun j => π^[t-(j+h)] x)
  have i : A.card = h := map_count q id (fun _ a => by exact a.trans (by omega))
    (fun _ _ _ _ e => e)
  have j : B.card = h := map_count q (fun j => t-(j+h))
    (fun _ a => by omega) (by intros; omega)
  have u : A ×ˢ B ⊆ univ.filter (fun u : X × X => Source f u.1 u.2 r h π) := by
    rintro ⟨z,b⟩ e
    obtain ⟨l,m⟩ := mem_product.mp e
    obtain ⟨u,hu,eq⟩ := mem_image.mp l
    obtain ⟨v,hv,ev⟩ := mem_image.mp m
    change π^[u] x = z at eq
    change π^[t-(v+h)] x = b at ev
    subst z b
    exact mem_filter.mpr ⟨mem_univ _,many p q g w (mem_range.mp hu) (mem_range.mp hv)⟩
  simpa only [card_product,i,j] using card_le_card u

end TraceArc

end PD3
