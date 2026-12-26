module

public import PD3.WireDiagonal

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


variable {q : ℝ} {s : X → X}
open Relation
variable (C : Chart 3 N G)


variable {t : ℕ}

include C in
omit [DecidableEq X] in
theorem span_both {S : Type*} {E : S → S → Prop} {a b : S} (p : S → X)
    (h : ∀ x y, E x y → ∀ z, G.dist z (p x) ≤ G.dist z (p y) + 1 ∧
      G.dist z (p y) ≤ G.dist z (p x) + 1)
    (e : 2*r < G.dist (p a) (p b)) (T : Finset X)
    (t : ∀ x, x ∈ T ↔ ∃ u, ReflTransGen E a u ∧ ReflTransGen E u b ∧ p u = x) :
    Spans G r T := by
  intro x hx k hk
  obtain ⟨u,g,l,rfl⟩ := (t _).mp hx
  let f := fun v => G.dist (p u) (p v)
  have m : f u = 0 := G.self _
  have y := C.across (le_refl (f a) : G.dist (p u) (p a) ≤ f a)
      (le_refl (f b) : G.dist (p u) (p b) ≤ f b)
  by_cases c : r < f b
  · obtain ⟨v,i,j,s⟩ := shell_point f (fun x y z => h x y z _) l
      (k := k) (by omega) (by omega)
    exact ⟨p v,(t _).mpr ⟨v,g.trans i,j,rfl⟩,s⟩
  obtain ⟨v,i,j,s⟩ := shell_point f (fun x y z => h x y z _) g
    (k := k) (by omega) (by omega)
  exact ⟨p v,(t _).mpr ⟨v,i,j.trans l,rfl⟩,s⟩

theorem bare_step {G : Ground X} (e : ∀ i, D.C₀.edge i ∈ G.edges)
    {f : I × X → ℝ} {t : ℝ} (u v : I × X)
    (h : highStep D.bare D.p D.cut f t u v) (x : X) :
    G.dist x u.2 ≤ G.dist x v.2 + 1 ∧ G.dist x v.2 ≤ G.dist x u.2 + 1 := by
  obtain ⟨_,_,w,_,rfl⟩ := h
  obtain ⟨i,y⟩ := u
  let r := blend D.locked D.w w
  change G.dist x y ≤ G.dist x (D.C₀.action r i y) + 1 ∧
    G.dist x (D.C₀.action r i y) ≤ G.dist x y + 1
  by_cases b : (D.C₀.edge i).Touch y
  · rcases b with rfl|rfl <;> cases d : r i
    · simp [Circuit.action,d]
    · simpa [Circuit.action,d] using G.step x _ (e i)
    · simp [Circuit.action,d]
    · simpa [Circuit.action,d,and_comm] using G.step x _ (e i)
  have t : D.C₀.action r i y = y := congrArg Prod.snd (D.C₀.fixed r i y b)
  simp [t]


namespace Layout
variable {D C} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  {d : ℕ} {b : ℝ} {x y : I × X}

include a v in
theorem sample (p : 0 ≤ b) (e : 0 < D.damp b y x) (w : r ≤ d)
    (u : 2*d < G.dist x.2 y.2) :
    ∃ g : ℕ → X, Moving.Thin G (range d) g (2*r+7) ∧
      ∀ i ∈ range d, ∃ z : I × X, z.2 = g i ∧ z ∉ D.unmarked ∧
        ¬blocked C B J R (D.cloud G R q l) (g i) ∧ D.damp b y x ≤ D.damp b y z := by
  let E := highStep D.bare D.p D.cut (D.damp b y) (D.damp b y x)
  let U := univ.filter fun t => ∃ z, ReflTransGen E x z ∧ ReflTransGen E z y ∧ z.2 = t
  have g : ReflTransGen E x y := Damped.high (D.bare_grounded v.active) p D.base e
  have h : Spans G d U :=
    span_both (C := C) (E := E) (a := x) (b := y) Prod.snd (D.bare_step v.edges) u U (fun _ => by simp [U])
  obtain ⟨f,l,m⟩ := Moving.shells C a.avoid h w (z := x.2)
    (mem_filter.mpr ⟨mem_univ _,x,.refl,g,rfl⟩)
  refine ⟨f,l,fun i hi => ?_⟩
  obtain ⟨f₁,f₂⟩ := m i hi
  obtain ⟨z,t,_,q⟩ := (mem_filter.mp f₁).2
  have c : D.damp b y x ≤ D.damp b y z := by
    rcases ReflTransGen.cases_tail t with q|⟨_,_,s⟩
    · exact (congrArg (D.damp b y) q).ge
    exact s.2.1
  exact ⟨z,q,fun n => (e.trans_le c).ne' (v.damp_zero p y z (mem_union_right _ n)),f₂,c⟩

end Layout
end Probe
end Gap

end PD3
