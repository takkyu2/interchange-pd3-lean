module

public import PD3.FourthControl

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

theorem swap_inside (h : x ∈ U) (g : y ∈ U) : (Equiv.swap x y).support ≤ U := by
  intro i e
  by_contra z
  exact (mem_support.mp e) (Equiv.swap_apply_of_ne_of_ne
    (fun t => z (t.symm ▸ h)) (fun t => z (t.symm ▸ g)))

theorem inside_mul (a : π.support ≤ U) (b : σ.support ≤ U) : (π*σ).support ≤ U := by
  intro i e
  by_contra q
  have e₀ : π i = i := notMem_support.mp (mt (@a i) q)
  have e₁ : σ i = i := notMem_support.mp (mt (@b i) q)
  exact (mem_support.mp e) (by rw [mul_apply,e₁,e₀])

theorem extend_inside (a : π.support ≤ U) (h : x ∈ U) (g : y ∈ U) :
    ∃ σ : Perm I, σ.support ≤ U ∧ σ x = y ∧ ∀ t, t ≠ x → π t ≠ y → σ t = π t := by
  have b : π x ∈ U := (isInvariant_of_support_le a x).mpr h
  refine ⟨Equiv.swap (π x) y * π,inside_mul (swap_inside b g) a,by simp,?_⟩
  exact fun t z w => Equiv.swap_apply_of_ne_of_ne (π.injective.ne z) w

variable {u v w z : I}

theorem move_two (hi : i ∈ U) (hj : j ∈ U) (hu : u ∈ U) (hv : v ∈ U)
    (a : i ≠ j) (b : u ≠ v) :
    ∃ π : Perm I, π.support ≤ U ∧ π i = u ∧ π j = v := by
  obtain ⟨π,t,e,r⟩ := extend_inside (swap_inside hi hu) hj hv
  exact ⟨π,t,(r i a (by simpa using b)).trans (Equiv.swap_apply_left ..),e⟩

theorem move_three (hi : i ∈ U) (hj : j ∈ U) (ha : a ∈ U)
    (hu : u ∈ U) (hv : v ∈ U) (hw : w ∈ U)
    (f : i ≠ j) (g : u ≠ v) (r : i ≠ a) (t : j ≠ a) (x : u ≠ w) (y : v ≠ w) :
    ∃ π : Perm I, π.support ≤ U ∧ π i = u ∧ π j = v ∧ π a = w := by
  obtain ⟨σ,c,d,e⟩ := move_two hi hj hu hv f g
  obtain ⟨π,b,l,k⟩ := extend_inside c ha hw
  exact ⟨π,b,(k i r (by rwa [d])).trans d,(k j t (by rwa [e])).trans e,l⟩

def Apart (U : Finset I) (i j a b : I) :=
  i ∈ U ∧ j ∈ U ∧ a ∈ U ∧ b ∈ U ∧ i ≠ j ∧
  i ≠ a ∧ j ≠ a ∧ i ≠ b ∧ j ≠ b ∧ a ≠ b

theorem move_four (l : Apart U i j a b) (r : Apart U u v w z) :
    ∃ π : Perm I, π.support ≤ U ∧ π i = u ∧ π j = v ∧ π a = w ∧ π b = z := by
  obtain ⟨hi,hj,ha,hb,f,a₀,a₁,b₀,b₁,e⟩ := l
  obtain ⟨hu,hv,hw,hz,g,c₀,c₁,d₀,d₁,t⟩ := r
  obtain ⟨σ,c,y₀,y₁,y₂⟩ := move_three hi hj ha hu hv hw f g a₀ a₁ c₀ c₁
  obtain ⟨π,d,s,k⟩ := extend_inside c hb hz
  exact ⟨π,d,(k i b₀ (by rwa [y₀])).trans y₀,(k j b₁ (by rwa [y₁])).trans y₁,
    (k a e (by rwa [y₂])).trans y₂,s⟩

abbrev Fourth (I : Type) := I → I → I → I → ℝ

def Sym (U : Finset I) (F : Fourth I) :=
  (∀ i j a b, F i j a b = F j i a b) ∧ (∀ i j a b, F i j a b = F i j b a) ∧
    ∀ π : Perm I, π.support ≤ U → ∀ i j a b, F (π i) (π j) (π a) (π b) = F i j a b

def OffBound (U : Finset I) (F : Fourth I) (p : ℝ) :=
  ∀ i ∈ U, ∀ j ∈ U, ∀ a ∈ U, ∀ b ∈ U, i ≠ j → a ≠ b → |F i j a b| ≤ p

variable {F : Fourth I}

theorem Sym.two (h : Sym U F) (d : 0 ≤ p) (g : OffBound U F p) :
    ∃ c, |c| ≤ p ∧ ∀ i ∈ U, ∀ j ∈ U, i ≠ j → F i j i j = c := by
  by_cases t : ∃ i ∈ U, ∃ j ∈ U, i ≠ j
  · obtain ⟨u,hu,v,hv,e⟩ := t
    refine ⟨_,g _ hu _ hv _ hu _ hv e e,fun i hi j hj a => ?_⟩
    obtain ⟨σ,b,f,x⟩ := move_two hu hv hi hj e a
    simpa only [f,x] using h.2.2 σ b u v u v
  exact ⟨0,by simpa using d,fun i hi j hj a => (t ⟨i,hi,j,hj,a⟩).elim⟩

def Triple (U : Finset I) (i j a : I) :=
  i ∈ U ∧ j ∈ U ∧ a ∈ U ∧ i ≠ j ∧ i ≠ a ∧ j ≠ a

theorem Sym.three (h : Sym U F) (d : 0 ≤ p) (g : OffBound U F p) :
    ∃ c, |c| ≤ p ∧ ∀ i j a, Triple U i j a → F i j i a = c := by
  by_cases t : ∃ i j a, Triple U i j a
  · obtain ⟨u,v,w,hu,hv,hw,e,r,s⟩ := t
    refine ⟨_,g _ hu _ hv _ hu _ hw e r,?_⟩
    rintro i j a ⟨hi,hj,ha,l,m,n⟩
    obtain ⟨σ,b,f,x,y⟩ := move_three hu hv hw hi hj ha e l r s m n
    simpa only [f,x,y] using h.2.2 σ b u v u w
  exact ⟨0,by simpa using d,fun i j a v => (t ⟨i,j,a,v⟩).elim⟩

theorem Sym.four (h : Sym U F) (d : 0 ≤ p) (g : OffBound U F p) :
    ∃ c, |c| ≤ p ∧ ∀ i j a b, Apart U i j a b → F i j a b = c := by
  by_cases t : ∃ i j a b, Apart U i j a b
  · obtain ⟨u,v,w,z,y⟩ := t
    obtain ⟨hu,hv,hw,hz,e,_,_,_,_,r⟩ := id y
    refine ⟨_,g _ hu _ hv _ hw _ hz e r,fun i j a b l => ?_⟩
    obtain ⟨σ,k,f,x,j₀,j₁⟩ := move_four y l
    simpa only [f,x,j₀,j₁] using h.2.2 σ k u v w z
  exact ⟨0,by simpa using d,fun i j a b v => (t ⟨i,j,a,b,v⟩).elim⟩

end Coarse
end Marks

end PD3
