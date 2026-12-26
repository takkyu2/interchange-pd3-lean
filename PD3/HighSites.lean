module

public import PD3.StaticBound
public import PD3.Spanning

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers
open Toth34.Route Toth34.Grid
namespace Gap
namespace Probe

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X)


open Relation

def uphill := Current.highStep D.net D.p D.cut D.h (D.h D.z)
def via := ReflTransGen D.uphill
def high := univ.filter fun x =>
  ∃ u, D.via D.z u ∧ D.via u D.y ∧ u ≠ D.y ∧ u.2 = x

theorem tip_fresh (t : D.z ∉ D.P) : D.z ∉ D.read := by
  have n : D.z ≠ D.y := fun e => t (e.symm ▸ start D.C D.A D.x)
  intro a
  rcases mem_union.mp a with b|b
  · have r (j : ℕ) : Live (D.C₀.perm D.w) D.P ((D.C₀.perm D.w)^[j] D.y) := by
      induction j with
      | zero => exact pin_live _ (start D.C D.A D.x)
      | succ j ih => rw [iterate_succ_apply',live_iff]; exact ih
    exact mem_dead.mp b (r (lag (D.C₀.perm D.w) D.Q D.y + 1))
  exact n (Current.input_root b (stopped D.C D.A D.B D.x D.w))

theorem terminal (u : I × X) (p : D.via D.y u) : u = D.y := by
  induction p with
  | refl => rfl
  | tail _ g ih =>
    have b : D.y ∈ D.cut := mem_union_left _ (start D.C D.A D.x)
    exact False.elim (g.1 (ih.symm ▸ b))

theorem via_fresh (t : D.z ∉ D.P) {u : I × X} (g : D.via D.z u) (n : u ≠ D.y) :
    u ∉ D.read := by
  induction g with
  | refl => exact D.tip_fresh t
  | @tail v u _ e ih =>
    obtain ⟨s,_,w,_,rfl⟩ := e
    exact fun b => ih (fun r => s (r.symm ▸ mem_union_left _ (start D.C D.A D.x)))
      (D.bypass w b n)

theorem high_nonempty (t : D.z ∉ D.P) (a : D.Active) (f : 0 < D.h D.z) :
    D.high.Nonempty := by
  have e : D.via D.z D.y := Current.hit_path (D.grounded a) f le_rfl
  have n : D.z ≠ D.y := by
    intro h
    apply t
    rw [h]
    exact start D.C D.A D.x
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,D.z,ReflTransGen.refl,e,n,rfl⟩⟩

theorem high_value (t : D.z ∉ D.P) {x : X} (b : x ∈ D.high) :
    ∃ i, (i,x) ∉ D.read ∧ D.h D.z ≤ D.h (i,x) := by
  obtain ⟨_,⟨i,y⟩,m,_,n,rfl⟩ := mem_filter.mp b
  refine ⟨i,D.via_fresh t m n,?_⟩
  rcases ReflTransGen.cases_tail m with q|⟨_,_,q⟩
  · exact (congrArg D.h q).ge
  exact q.2.1

theorem up_step {G : Ground X} (e : ∀ i, D.C₀.edge i ∈ G.edges)
    (u v : I × X) (h : D.uphill u v) (x : X) :
    G.dist x u.2 ≤ G.dist x v.2 + 1 ∧ G.dist x v.2 ≤ G.dist x u.2 + 1 := by
  obtain ⟨_,_,w,_,rfl⟩ := h
  obtain ⟨i,y⟩ := u
  let r := blend D.bits D.w w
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

theorem high_spans {G : Ground X} {N : ℕ} (C : Chart 3 N G)
    (e : ∀ i, D.C₀.edge i ∈ G.edges) {r : ℕ}
    (b : ball G D.x (2*r) ⊆ D.B) (t : D.z ∉ D.P) :
    Spans G r D.high := by
  have d : 2*r < G.dist D.z.2 D.y.2 := by
    rw [C.symm]
    exact not_le.mp (fun h => (far D.C D.A D.B D.x D.w t).2 (b (mem_ball.mpr h)))
  exact span_path C Prod.snd (D.up_step e) (D.terminal) d D.high
    (by intro x; simp [high,via])

theorem external_zero (a : D.Active) {u : X} (s : u ∈ D.A) (n : D.x ∉ D.A) :
    (D.i₀,u) ∉ D.read ∧ D.h₀ u = 0 := by
  have b : (D.i₀,u) ∈ D.P := (in_face ..).mpr ⟨rfl,mem_insert_of_mem s⟩
  have t : (D.i₀,u) ≠ D.y := fun e => n ((Prod.mk.inj e).2 ▸ s)
  exact ⟨fun m => t (Current.read_pin (show D.P ⊆ D.Q from subset_union_left) m b),
    (Current.hit_pin (D.grounded a) _ (mem_union_left _ b)).trans (ind_false t)⟩

end Probe
end Gap

end PD3
