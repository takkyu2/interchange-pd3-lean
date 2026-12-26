module

public import PD3.Visit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) (A : Finset I) (u : I × X → ℝ)
  {G : Ground X} {low K : ℝ} {h : I → Bool} {l : List I}

open Alarm Current
variable {N B J r R H : ℕ} (C : Chart 3 N G) {q F : ℝ} {m v : List I}

def factor (X : Type) [Fintype X] (B J r R : ℕ) (K low F : ℝ) :=
  ((delay r:ℝ)+1) * ((1+F) * Real.sqrt (vol X * ((1+K)/low)) +
    ((2*R+1:ℕ):ℝ)^3 * ((oscFactor B R * vol X / 16^J) * Real.sqrt (8*constant K low)))

omit [DecidableEq X] in
theorem factor_nn (B J r R : ℕ) (K low F : ℝ) (f : 0 ≤ F) :
    0 ≤ factor X B J r R K low F := by
  have := oscFactor_nn B R
  unfold factor vol
  positivity

theorem centered (a : D.Active) (e : D.p = Flags.rates low h)
    (z : 0 < low) (b : low ≤ 1/2) (c : Flags.Complete D.C G l K h) (k : D.stable A u)
    (p : 0 ≤ K) (o : D.C.order = l ++ m) (t : ∀ i ∈ l, i ∉ A)
    (g : RangeOK B N J) (amp : Ample B) (rn : R ≤ N) (q₀ : 0 ≤ q)
    (edges : ∀ i, D.C₀.edge i ∈ G.edges) (w : D.accessible C B J r H R q (l ++ v))
    (f : (D.marked.card:ℝ) ≤ F) (u₀ : ∀ x ∈ D.cut, u x = 0) :
    ∃ α : ℝ, ∑ x ∈ D.unseen, |D.potentialAt u x - α| ≤
      factor X B J r R K low F * Real.sqrt (D.work A u) := by
  have s : D.walls l ⊆ D.walls (l ++ v) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact (mem_filter.mp hx).2.imp_right fun j y =>
      j (fun i hi => y i (List.mem_append_left _ hi))
  have y := D.grid_bound A u a e z b c k p o t s
  have l₀ := D.total_change u
  have v₀ := D.total_flux A u a e z b c k p
  have u₁ (x) (d : x ∈ D.marked) : D.potentialAt u x = 0 :=
    u₀ _ (mem_union_left _ ((in_face ..).mpr ⟨rfl,d⟩))
  have bound := centered_bound C g amp rn (D.C.spatial D.w) D.spatial_inj D.unseen D.marked
    (D.walls (l ++ v)) (D.potentialAt u) u₁ (D.hits_zero u u₀) (delay r)
    (D.visit C g q₀ edges w)
  refine ⟨_,bound.trans ?_⟩
  unfold factor
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul _ _ (Real.sqrt _),mul_assoc (1+F),mul_assoc (_^3),mul_assoc (_ / _)]
  have y₁ := (Real.sqrt_le_sqrt y).trans_eq (Real.sqrt_mul (by unfold constant; positivity) _)
  have l₁ := l₀.trans ((Real.le_sqrt_of_sq_le v₀).trans_eq (Real.sqrt_mul (by unfold vol; positivity) _))
  have f₁ := (Nat.cast_nonneg _).trans f
  have t₁ := oscFactor_nn B R
  refine add_le_add (mul_le_mul (by linarith) l₁ (sum_nonneg fun _ _ => abs_nonneg _)
    (by positivity)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact mul_le_mul_of_nonneg_left y₁ (by unfold vol; positivity)

/-- Charges on the spatial layer, independent of the outgoing arrow. -/
def loadRow (f : X → ℝ) (z : I × X) := if z.1 = D.i₀ then f z.2 else 0

def field (f : X → ℝ) := green (D.reset A) D.p D.cut (D.loadRow f)

def observe (S : Schedule I X) (P Q : Finset (I × X)) (x : I × X) (A : Finset I)
    (w : I → Bool) :=
  (observeArc S.circuit.wiring P Q x w, blend A w (fun _ => false))

theorem cell : Fiber D.C₀.wiring (observe D.C D.P D.Q D.y A) D.w (D.bits ∪ A) D.cut := by
  intro v
  have r := read_fiber D.C₀.wiring D.P (show D.y ∈ D.Q from
    mem_union_left _ (start D.C D.A D.x)) D.w
  simp only [observe,Prod.mk.injEq,r v]
  constructor
  · rintro ⟨⟨p,w⟩,l⟩
    refine ⟨fun i hi => ?_,w⟩
    rcases mem_union.mp hi with s|s
    · exact p i s
    simpa [blend,s] using congrFun l i
  rintro ⟨k,l⟩
  exact ⟨⟨fun i hi => k i (mem_union_left _ hi),l⟩,blend_of_agree
    (fun i hi => k i (mem_union_right _ hi)) _⟩

theorem ground (a : D.Active) : Grounded (D.reset A) D.p D.cut :=
  (D.cell A).grounded a

theorem field_zero (a : D.Active) (f : X → ℝ) :
    ∀ z ∈ D.cut, D.field A f z = 0 := fun _ hz => green_zero (D.ground A a) _ hz

theorem field_stable (a : D.Active) (f : X → ℝ) : D.stable A (D.field A f) := by
  intro z h
  by_cases t : z ∈ D.unmarked
  · have e (v : I → Bool) : (D.reset A).perm v z = D.truePerm z :=
      output_eq D.C₀.wiring z _ _ fun i hi =>
        ite_eq_left (mem_union_left A ((exposed_iff ..).mpr ⟨z,mem_union_left _ t,hi⟩))
    have w : D.truePerm z ∈ D.unmarked := (dead_closed ..).mpr t
    simp only [transition,e,D.field_zero A a f _ (mem_union_right _ t),
      D.field_zero A a f _ (mem_union_right _ w),Law.const]
  have u : z ∉ D.P := by
    obtain ⟨i,x⟩ := z
    exact fun d => h ((in_face ..).mp d).1
  exact sub_eq_zero.mp ((green_interior (D.ground A a) (D.loadRow f)
    (mt mem_union.mp (not_or.mpr ⟨u,t⟩))).trans (ite_eq_right h))

end Probe
end Gap

end PD3
