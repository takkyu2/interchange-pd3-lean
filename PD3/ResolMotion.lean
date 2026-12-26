module

public import PD3.ResolSpatial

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


open Current.Resol

def nodeValue (η : X → X → ℝ) (x z : I × X) := η x.2 z.2

def gateValue (η : X → X → ℝ) (x y z : I × X) :=
  η (if x.2 = y.2 then x.2 else (D.C.edge x.1).x) z.2

def tame (G : Ground X) (M : ℝ) (η : X → X → ℝ) :=
  (∀ z, η z z = 0) ∧ ∀ x y z, |η x z - η y z| ≤ M * G.dist x y

namespace Window
variable {D} (v : D.Window G l h K low) {w : I → Bool} {M : ℝ} {η : X → X → ℝ}
include v

theorem motion (p : 0 < (joint D.p).mass w) (x : I × X) :
    let y := D.bare.perm w x
    let e := D.C.edge x.1
    x.2 = y.2 ∨ x ∈ D.events h ∧
      ((x.2 = e.x ∧ y.2 = e.y) ∨ (x.2 = e.y ∧ y.2 = e.x)) := by
  obtain ⟨i,x⟩ := x
  change x = (D.C₀.perm (blend D.locked D.w w) (i,x)).2 ∨ _
  by_cases t : (D.C.edge i).Touch x
  · cases b : blend D.locked D.w w i
    · exact Or.inl (by simp [Circuit.action,b])
    refine Or.inr ⟨mem_union_right _ ((D.in_slit ..).mpr
      ⟨mem_univ _,t,v.active_blend p i b⟩),?_⟩
    change (x = _ ∧ (D.C₀.perm (blend D.locked D.w w) (i,x)).2 = _) ∨
      (x = _ ∧ (D.C₀.perm (blend D.locked D.w w) (i,x)).2 = _)
    rcases t with rfl|rfl <;> simp [Circuit.action,b,show D.C₀.edge i = D.C.edge i from rfl]
  rw [D.C₀.fixed _ _ _ t]
  exact Or.inl rfl

theorem gate_step (p : 0 < (joint D.p).mass w) (x : I × X)
    (n : 0 ≤ M) (e : tame G M η) :
    let y := D.bare.perm w x
    G.dist x.2 y.2 ≤ 1 ∧
    (∀ z, |D.gateValue η x y z - nodeValue η x z| ≤ M * ind (x ∈ D.events h)) ∧
    (∀ z, |D.gateValue η x y z - nodeValue η y z| ≤ M * ind (x ∈ D.events h)) := by
  intro y
  rcases v.motion p x with b|⟨b,j⟩
  · have l := mul_nonneg n (ind_mem (x ∈ D.events h)).1
    change x.2 = y.2 at b
    simp [gateValue,nodeValue,b,G.self,l]
  let k := D.C.edge x.1
  have u := G.step k.x k (v.edges x.1)
  have r := G.step k.y k (v.edges x.1)
  have q : G.dist k.x k.y ≤ 1 := by simpa [G.self] using u.2
  have q' : G.dist k.y k.x ≤ 1 := by simpa [G.self] using r.1
  have a (z) : |η k.x z - η k.y z| ≤ M :=
    (e.2 _ _ _).trans (mul_le_of_le_one_right n (by exact_mod_cast q))
  change (x.2 = k.x ∧ y.2 = k.y) ∨ (x.2 = k.y ∧ y.2 = k.x) at j
  rcases j with ⟨l,t⟩|⟨l,t⟩ <;>
    simp [gateValue,nodeValue,ind_true b,l,t,← show k = D.C.edge x.1 from rfl,
      k.ne,k.ne.symm,n,q,q',a]


theorem gate_gauge (f : I → ℝ) (φ : X → ℝ) (u : X → X → ℝ)
    (e : ∀ i z, f i * (φ (D.C.edge i).x - η (D.C.edge i).x z) =
      u z (D.C.edge i).y - u z (D.C.edge i).x)
    (p : 0 < (joint D.p).mass w) (x z : I × X) :
    let y := D.bare.perm w x
    D.test f φ x y - (u z.2 y.2 - u z.2 x.2) =
      GateCharge.spatial D.C₀ f x y * D.gateValue η x y z := by
  intro y
  rw [D.test_row]
  let k := D.C.edge x.1
  have a : f x.1 * (φ k.x - η k.x z.2) = u z.2 k.y - u z.2 k.x := e _ _
  rcases v.motion p x with b|⟨_,j⟩
  · change x.2 = y.2 at b
    have q : GateCharge.spatial D.C₀ f x y = 0 := by
      simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed,b]
    simp [q,b]
  change (x.2 = k.x ∧ y.2 = k.y) ∨ (x.2 = k.y ∧ y.2 = k.x) at j
  rcases j with ⟨l,t⟩|⟨l,t⟩ <;>
    simp only [GateCharge.spatial,GateCharge.weight,GateCharge.signed,gateValue,
      show D.C₀.edge x.1 = k from rfl,show D.C.edge x.1 = k from rfl,l,t,k.ne,k.ne.symm,
      ↓reduceIte] <;> linarith only [a]


theorem res_idle {β : ℝ} (d : 0 ≤ β) (e : tame G M η) :
    D.Idle h (anchor D.bare D.p D.cut (D.events h) β (nodeValue η)) := by
  refine ⟨D.i₀,fun i x u _ b => ?_⟩
  have k : (i,x) ∉ D.events h := by
    rw [events,mem_union,D.in_base,D.in_slit]
    simp [u,b]
  have q (f) (p : 0 < (joint D.p).mass f) : x = (D.bare.perm f (i,x)).2 :=
    (v.motion p (i,x)).resolve_right (fun t => k t.1)
  have t := q D.w v.active
  rw [D.bare_self] at t
  apply sub_eq_zero.mpr
  symm
  refine anchor_idle (D.bare_grounded v.active) d (fun w m =>
    Prod.ext rfl ((q w m).symm.trans t)) (e.1 _) (e.1 _) ?_
  exact funext fun z => congrArg (fun u => η u z.2) t

theorem actual_cost_bound (f : I → ℝ) (k : ∀ i, |f i| ≤ 1) :
    freshEnergy D.bare D.p (GateCharge.spatial D.C₀ f) ≤ K * vol X := by
  have a : (∑ z, ind (z ∈ D.slit h univ)) = ((D.slit h univ).card:ℝ) := by
    simpa only [total,Law.const] using (total_ind D.bare D.p (D.slit h univ)).1
  apply le_trans _ (a.le.trans v.slit_volume)
  refine sum_le_sum fun z _ => ?_
  rw [← Law.const (joint D.p) (ind _)]
  refine Law.mono_on _ fun w p => ?_
  by_cases d : row D.bare (GateCharge.spatial D.C₀ f) w z = 0
  · rw [d,zero_pow (by decide : 2 ≠ 0)]
    exact (ind_mem _).1
  rw [ind_true ((D.in_slit ..).mpr ⟨mem_univ _,v.moving_port p z d⟩)]
  rw [row,← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) ((D.spatial_bound f _ _).trans (k _)) 2).trans_eq
    (one_pow _)

end Window
end Probe
end Gap

end PD3
