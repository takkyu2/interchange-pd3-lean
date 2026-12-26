module

public import PD3.PortPair
public import PD3.ContactCost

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

variable {ψ : X → X} {Z : Finset X}

def nearest (B J : ℕ) (O : Finset X) (ψ : X → X) :=
  ∀ x H, (∃ y, port C B J 16 H O x y) → port C B J 16 H O x (ψ x)

theorem place_near (g : RangeOK B N J) (l : j+6 ≤ J) (v : covered C B J 16 j O) :
    ∃ ψ, placed C B J j O ψ ∧ nearest C B J O ψ := by
  have b : 0 < B := by linarith [g.base]
  have e (x) : ∃ H, ∃ y, port C B J 16 H O x y := ⟨_,v.2 x⟩
  choose ψ h using fun x => Nat.find_spec (e x)
  have w : nearest C B J O ψ := fun x H p => port_mono C (h x) (G.self x).le
    ((zero_add _).le.trans (Nat.find_min' (e x) p))
  refine ⟨ψ,fun x => ?_,w⟩
  obtain ⟨i,m,t,q⟩ := pick_port C g (by decide : 0 < 16) le_rfl
    (show j ≤ J by omega) v.1 (reach_room g l).1 (v.2 x)
  exact ⟨i,m,w x _ t,q _ (tariff_one b)⟩

theorem blocked_weaken (r : 16 ≤ R) (v : O ⊆ Z) (m : blocked C B J 16 O x) :
    blocked C B J R Z x := by
  obtain ⟨i,k,u,d,T,t,h⟩ := m
  obtain ⟨z,b,w⟩ := mem_biUnion.mp d
  exact ⟨i,k,u,mem_biUnion.mpr ⟨z,b,in_cube.mpr ((in_cube.mp w).mono (by omega))⟩,T,t,h.trans v⟩

def clearNear (B J j R : ℕ) (Z : Finset X) (x : X) :=
  ∀ i, j ≤ i → i ≤ J → ¬trigger C B R i Z x

def reaches (B J j R : ℕ) (Z : Finset X) (x : X) :=
  ∀ T, Spans G (width B R j) T → ∀ y ∈ T, G.dist x y ≤ width B R j →
    ∃ w ∈ T, G.dist y w ≤ width B R j ∧ ¬blocked C B J R Z w

theorem clear_reaches (g : RangeOK B N J) (v : 0 < R) (t : j ≤ J) (jk : j ≤ k)
    (u₀ : clearAbove C B J R k Z) (w : clearNear C B k j R Z x) : reaches C B J j R Z x := by
  intro T u y hy d
  by_contra! f
  refine w j le_rfl jk (saturated C g v u t le_rfl hy d ?_)
  intro z hz dz
  obtain ⟨i,k,r⟩ := f z hz dz
  rcases le_total i j with l|l
  · exact ⟨i,l,r⟩
  have b : 0 < B := by linarith [g.base]
  have s := C.triangle d dz
  have h := width_mono b R l
  exact (w i l (u₀ i k z r) (shadow_catalog C g k v (by omega : G.dist x z ≤ 2*width B R i) r)).elim


theorem reaches_port (g : RangeOK B N J) (r : 16 ≤ R) (v : O ⊆ Z)
    (a : 4*width B R j < N) (w : reaches C B J j R Z x) (h : nearest C B J O ψ)
    (d : G.dist x y ≤ width B R j) : port C B J 16 (width B R j) O y (ψ y) := by
  have m := ray_start C (C.root y) (width B R j)
  rw [C.repr] at m
  obtain ⟨z,_,e,t⟩ := w _ (wide_ray C _ a) y m d
  have b : ¬Alarm.red C B J R Z z := by
    rintro ⟨i,k,u⟩
    exact t (blocked_of_atom C rfl k u)
  obtain ⟨l,u,f⟩ := Alarm.green_site C g b
  exact h _ _ ⟨l,fun k => f (v k),z,e,fun k => t (blocked_weaken C r v k),mem_ball.mp u⟩

def accessible (B J i R : ℕ) (O Z : Finset X) (ψ : X → X) (x : X) :=
  (∀ T, Spans G (width B R i) T → x ∈ T →
    ∃ z ∈ T, G.dist x z ≤ width B R i ∧ ¬blocked C B J R Z z) ∧
  ∀ y, G.dist x y ≤ width B R (i+1) →
    port C B J 16 (width B R (i+1)) O y (ψ y)

theorem free_level (g : RangeOK B N J) (r : 16 ≤ R) (v : O ⊆ Z)
    (m : i+1 ≤ J) (mk : i+1 ≤ k) (a : 4*width B R (i+1) < N)
    (u₀ : clearAbove C B J R k Z) (w : clearNear C B k i R Z x) (h : nearest C B J O ψ) :
    accessible C B J i R O Z ψ x :=
  ⟨fun T t u => clear_reaches C g (by omega : 0 < R) (by omega) (by omega) u₀ w T t x u
    ((G.self x).trans_le (Nat.zero_le _)),fun _ d => reaches_port C g r v a
      (clear_reaches C g (by omega) m mk u₀ (fun k e => w k (by omega))) h d⟩



def navigable (B J j R : ℕ) (Z : Finset X) :=
  clearAbove C B J R j Z ∧
  Frequent G (width B R j) (width B R j) (blocked C B J R Z)

theorem local_scale (g : RangeOK B N J) (r : 16 ≤ R) (v : O ⊆ Z)
    (m : j+1 ≤ J) (a : 4*width B R (j+1) < N)
    (w : navigable C B J j R Z) (h : nearest C B J O ψ) (x : X) :
    ∃ i ≤ j, accessible C B J i R O Z ψ x ∧
      ∀ A : ℝ, 1 ≤ A → A^i ≤ tax C B j R Z x A := by
  have b : 0 < B := by linarith [g.base]
  have y := grow_width g.base R j
  have t₀ : accessible C B J j R O Z ψ x := by
    refine ⟨fun T t u => w.2 _ t _ u,fun z _ => h _ _ ?_⟩
    obtain ⟨l,k,c,d,q,u⟩ := port_exists C g (by omega) w.2 z
    exact ⟨l,fun t => k (v t),c,by omega,fun t => q (blocked_weaken C r v t),u⟩
  have e : ∃ i, accessible C B J i R O Z ψ x := ⟨j,t₀⟩
  have f := Nat.find_min' e t₀
  refine ⟨_,f,Nat.find_spec e,fun A l => ?_⟩
  by_cases n : Nat.find e = 0
  · rw [n,pow_zero]
    exact tax_one C (zero_le_one.trans l)
  let i := Nat.find e - 1
  have z : i < Nat.find e := by unfold i; omega
  have d : ¬clearNear C B j i R Z x := by
    intro t
    have := width_mono b R (show i+1 ≤ j+1 by omega)
    exact Nat.find_min e z (free_level C g r v (by omega) (by omega) (by omega) w.1 t h)
  unfold clearNear at d
  push Not at d
  obtain ⟨k,d₁,d₂,t⟩ := d
  have u : Nat.find e ≤ k+1 := by unfold i at d₁; omega
  exact (pow_le_pow_right₀ l u).trans (tax_lead C l d₂ t)

end Conduct
end Gap

end PD3
