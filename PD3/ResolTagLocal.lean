module

public import PD3.ResolTag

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

section

variable {D} {Y : Finset (I × X)} {z : I × X} {a : X} {o u : Environment I}
    {f : I → ℝ} {T : ℕ} {good : (I → Bool) → Prop}

variable {s : ℕ} (edge : ∀ i, D.C.edge i ∈ G.edges)
    (v : D.here G a (s+1) o u) (k : H ≤ s)
    (j₀ : 2*r+1 ≤ H)
    (t : D.sheltered G a H s o.2) (t' : D.sheltered G a H s u.2)
include edge v k j₀ t t'

theorem here.door (l : ∀ z ∈ Y, G.dist a z.2 ≤ 2*r)
    (b : (D.wired o.2).doorway o.1 Y) :
    (D.wired u.2).doorway u.1 Y := by
  obtain ⟨i,p,q⟩ := b
  have e := G.step a _ (edge i)
  have m : G.dist a (D.C.edge i).x ≤ H ∧ G.dist a (D.C.edge i).y ≤ H := by
    rcases q with ⟨h,_⟩|⟨h,_⟩
    · have t : G.dist a (D.C.edge i).x ≤ 2*r := l _ h
      omega
    have t : G.dist a (D.C.edge i).y ≤ 2*r := l _ h
    omega
  refine ⟨i,((v i (m.1.trans (by omega))).1.symm.trans p),?_⟩
  rcases q with ⟨h,d⟩|⟨h,d⟩
  · exact Or.inl ⟨h,mt (v.unmarked_iff edge t t' (z := (i,(D.C.edge i).y)) m.2).mpr d⟩
  exact Or.inr ⟨h,mt (v.unmarked_iff edge t t' (z := (i,(D.C.edge i).x)) m.1).mpr d⟩

theorem here.tag_equal (b : z.2 = a) (f : I → ℝ) (φ : X → ℝ) :
    (D.wired o.2).tagRow G o.1 r f φ z = (D.wired u.2).tagRow G u.1 r f φ z := by
  have j : G.dist a z.2 ≤ H := by rw [b,G.self]; omega
  by_cases m : z ∈ (D.wired o.2).unmarked
  · obtain ⟨Y,⟨c,g⟩,_⟩ := one_cycle m
    have c' := v.cycle edge c (t _ c _ g j)
    rw [(D.wired o.2).tag_at G o.1 r f φ c g,(D.wired u.2).tag_at G u.1 r f φ c' g]
    by_cases n : compactLoop G r Y
    · have l : ∀ w ∈ Y, G.dist a w.2 ≤ 2*r := by rw [← b]; exact n z g
      have e : (D.wired o.2).doorway o.1 Y ↔ (D.wired u.2).doorway u.1 Y :=
        ⟨v.door edge k j₀ t t' l,v.symm.door edge k j₀ t' t l⟩
      simp only [tagged,e]
      have d := v.true_step edge (j.trans k)
      change D.C₀.wiring.perm o.2 z = D.C₀.wiring.perm u.2 z at d
      simp only [row,wired,d]
    simp [tagged,n]
  rw [(D.wired o.2).tag_free G o.1 r f φ m,
    (D.wired u.2).tag_free G u.1 r f φ (mt (v.unmarked_iff edge t t' j).mpr m)]

theorem here.site_equal (f : I → ℝ) (φ : X → ℝ) :
    (D.wired o.2).tagSite G o.1 r f φ a = (D.wired u.2).tagSite G u.1 r f φ a := by
  have d : (D.wired o.2).atSite o.1 a = (D.wired u.2).atSite u.1 a := by
    ext z
    simp only [atSite,mem_filter]
    exact and_congr_left (fun e => v.events_iff edge (z := z) (by rw [e,G.self]; omega))
  unfold tagSite rootSum
  rw [d]
  exact sum_congr rfl fun z h => v.tag_equal edge k j₀ t t' (mem_filter.mp h).2 f φ


end

variable {D} {Y : Finset (I × X)} {z : I × X} {a : X} {o u : Environment I}
    {f : I → ℝ} {T : ℕ} {good : (I → Bool) → Prop}


namespace Window
variable (v : D.Window G l h K low) (C : Chart 3 N G) (d : 0 < T) (b : ∀ i, |f i| ≤ 1)
include v C d b

theorem tag_row_bound (x : X) (r : ℕ) (z : I × X) :
    |D.tagRow G h r f (Tent.weight G T x) z| ≤
      ind (z ∈ D.slit h (ball G x (T+2*r+1))) * ((2*r+1:ℕ):ℝ) / (T:ℝ)^3 := by
  have y := mul_nonneg (ind_mem (z ∈ D.slit h (ball G x (T+2*r+1)))).1
    (Nat.cast_nonneg (α := ℝ) (2*r+1))
  by_cases e : z ∈ D.unmarked
  · obtain ⟨Y,⟨m,j⟩,_⟩ := one_cycle e
    rw [D.tag_at G h r f _ m j,tagged]
    split
    · rw [abs_zero]
      exact div_nonneg y (by positivity)
    next i =>
      have n := (internal_iff.mp m).2.2.1
      rw [originSite,dite_eq_left n]
      exact v.row_oscillation C b d x _ (not_not.mp (not_or.mp i).2 _ (Classical.choose_spec n) _ j)
  rw [D.tag_free G h r f _ e,abs_zero]
  exact div_nonneg y (by positivity)

theorem tag_bound (x : X) (r : ℕ) (a : X) :
    |D.tagSite G h r f (Tent.weight G T x) a| ≤ (1+K)*(((2*r+1:ℕ):ℝ)/T^3) := by
  refine v.root_bound a (by positivity) (fun z _ _ => (v.tag_row_bound C d b x r z).trans ?_)
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (ind_mem _).2)
    (by positivity)

theorem tag_off (x : X) (r : ℕ) (j : T+2*r+1 < G.dist x a) :
    D.tagSite G h r f (Tent.weight G T x) a = 0 := by
  apply sum_eq_zero
  intro z u
  have e : z ∉ D.slit h (ball G x (T+2*r+1)) :=
    fun n => j.not_ge (by
      have c := mem_ball.mp ((D.in_slit ..).mp n).1
      rwa [(mem_filter.mp u).2] at c)
  have g := v.tag_row_bound C d b x r z
  rw [ind_false e,zero_mul,zero_div] at g
  exact abs_nonpos_iff.mp g
end Window

end Probe
end Gap

end PD3
