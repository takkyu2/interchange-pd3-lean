module

public import PD3.MatchPanel

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Harmonic (Vertex around moving)
namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}

def offset (x v : Point 3 n) : Vec :=
  ((world n).near (le_refl ((tor n).dist x v))).choose - x.val

theorem offset_bound (x v : Point 3 n) :
    Close ((tor n).dist x v) 0 (offset x v) := by
  intro i
  rw [Pi.zero_apply,zero_sub,abs_neg]
  exact (delta_data i x v).2

theorem place_offset (x : Root n s m) (v : Point 3 n) :
    place x (offset x.2 v) = v := by
  rw [place,atPos,offset,sub_add_cancel]
  exact ((world n).near (le_refl ((tor n).dist x.2 v))).choose_spec.1

theorem place_dist (x : Root n s m) (v : Close R 0 z) :
    (tor n).dist x.2 (place x z) ≤ R := by
  simpa only [place,at_zero] using at_dist x.2 v

theorem offset_place (x : Root n s m) (h : 2*R < side n) (v : Close R 0 z) :
    offset x.2 (place x z) = z :=
  at_inj x.2 (((offset_bound x.2 (place x z)).mono (place_dist x v)).symm.tri v)
    (by omega) (place_offset x _)

def render (P : Panel Ω s m) (α : Fin 3) (ω : Ω) (x : Root n s m) (y : Vertex n s m) :=
  if y ∈ (sample P.setup x.1).unmarked then 0 else
    P.project α ω x (offset x.2 y.2) y.1

theorem Uses.size (u : P.Uses D R ω l x) : 2*R < side n := by
  have := u.large
  have := u.2.2.2.2.1
  omega

theorem Uses.zero (u : P.Uses D R ω l x) (α : Fin 3) {y : Vertex n s m}
    (d : (tor n).dist x.2 y.2 ≤ R) (h : y ∈ (sample P.setup x.1).cut) :
    P.render α ω x y = 0 := by
  rcases mem_union.mp h with p|p
  · have e := no_pin u.2.1 ((offset_bound _ _).mono d) y.1
    rw [place_offset] at e
    exact (e p).elim
  exact ite_eq_left p

theorem Uses.imprint (u : P.Uses D R ω l x) (h : Close R 0 z)
    (α : Fin 3) (i : Indices 3 n s m) :
    P.render α ω x (i,place x z) = if (i,place x z) ∈ (sample P.setup x.1).unmarked
      then 0 else P.project α ω x z i := by
  simp only [render,offset_place x u.size h]

theorem Uses.change_render (u : P.Uses D R ω l x) (h : k.inside R)
    (v : k.bit x = true) (α : Fin 3) (r b : Bool) :
    P.render α ω x (k.finish P.setup x r b) - P.render α ω x (k.start x r) =
      P.mix (P.changeAt α k r b) ω := by
  have w : Close R 0 (k.landing P.setup x r b) := h _
  have a : k.finish P.setup x r b ∈ (sample P.setup x.1).unmarked ↔
      k.start x r ∈ (sample P.setup x.1).unmarked :=
    bare_iff (sample P.setup x.1) (fun _ => b) _
  by_cases d : k.start x r ∈ (sample P.setup x.1).unmarked
  · rw [render,ite_eq_left (a.mpr d),render,ite_eq_left d,sub_zero,u.dead_zero h v α r b d]
  have m₀ := mt a.mp d
  rw [render,ite_eq_right m₀,render,ite_eq_right d]
  simp only [Key.finish,Key.start,k.land,offset_place x u.size w,offset_place x u.size (h r)]
  exact u.gradient h v α r b

theorem Uses.quiet_render (u : P.Uses D R ω l x) (h : Close R 0 z)
    (α : Fin 3) (v : touchAt x z i ≠ true)
    (b : Bool) (v₁ : 0 < ((sample P.setup x.1).p i).mass b) :
    P.render α ω x (branch (sample P.setup x.1) b (i,place x z)) = P.render α ω x (i,place x z) := by
  let T := sample P.setup x.1
  have a : branch T b (i,place x z) ∈ T.unmarked ↔ (i,place x z) ∈ T.unmarked :=
    bare_iff T (fun _ => b) _
  have g := branch_idle T u.2.1.1.2 rfl (mt contact_iff.mpr v) b v₁
  rw [g] at a ⊢
  simp only [u.imprint h,a,u.quiet h α v,T]
  rfl
end Panel

namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}

theorem Uses.rendered (u : P.Uses D (R+3) ω l x) (α : Fin 3)
    (z₀ : Close R 0 z) (i : Indices 3 n s m) :
    transition (sample P.setup x.1).bare (sample P.setup x.1).p (P.render α ω x) (i,place x z) =
      P.render α ω x (i,place x z) := by
  let T := sample P.setup x.1
  let f := P.render α ω x
  rw [Probe.bare_row]
  by_cases w : touchAt x z i = true
  · obtain ⟨k,r,rfl,rfl,v⟩ := Key.from_touch w
    have h : k.inside (R+3) := fun b => (k.around z₀ b).mono (by omega)
    change (T.p (k.idAt x)).E (fun b => f (k.finish P.setup x r b)) = f (k.start x r)
    rw [show T.p (k.idAt x) = _ from k.rate P.setup v]
    have a := u.harmonic h v α r
    simp_rw [← u.change_render h v α r] at a
    rw [Law.sub,Law.const] at a
    exact sub_eq_zero.mp a
  change (T.p i).E (fun b => f (branch T b (i,place x z))) = f (i,place x z)
  exact ((T.p i).congr_on fun b t => u.quiet_render (z₀.mono (by omega)) α w b t).trans
    (Law.const ..)

theorem Uses.caloric (u : P.Uses D (R+3) ω l x) (α : Fin 3) (g : 0 < R) :
    Harmonic.Caloric (sample P.setup x.1).bare (sample P.setup x.1).p
      (around R x.2) (P.render α ω x) := by
  rintro ⟨i,v⟩ h
  have t := u.rendered α ((offset_bound _ _).mono (Harmonic.location_close g h)) i
  rwa [place_offset] at t

end Panel

end Gap.Sync

end PD3
