module

public import PD3.SliceArc
public import PD3.Contact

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

open Contact

def FixedBy (A : Finset I) (W : (I → Bool) → X → X → ℝ) :=
  ∀ u v, (∀ i ∈ A, u i = v i) → W u = W v

variable {W : (I → Bool) → X → X → ℝ}

theorem same_row (full : D.B = univ) (fixed : FixedBy A W)
    {w : I → Bool} (d : observe D.C D.P D.Q D.y A w = observe D.C D.P D.Q D.y A D.w) :
    netRow (W w) (turn D.C w) D.marked D.x =
    netRow (W D.w) D.period D.marked D.x := by
  have k := ((D.cell A) w).mp d
  refine unchanged (fixed w D.w (fun i hi => k.1 _ (mem_union_right _ hi))) ?_ ?_
  · have y := congrArg (fun p => p.1.1) d
    exact (slice_dead D.C w D.marked).symm.trans
      ((congrArg (slice D.i₀) y).trans (slice_dead D.C D.w D.marked))
  have t := congrArg (fun p => p.1.2.1) d
  change inputs (D.C₀.perm w) D.Q D.y = inputs D.truePerm D.Q D.y at t
  rw [show D.Q = D.P by simp [Q,stop,full,face,P]] at t
  exact (slice_arc D.C w (mem_insert_self D.x D.A)).symm.trans
    ((congrArg (slice D.i₀) t).trans (slice_arc D.C D.w (mem_insert_self D.x D.A)))

theorem one_row (a : D.Active) (e : D.p = Flags.rates low h)
    (z : 0 < low) (b : low ≤ 1/2) (c : Flags.Complete D.C G l K h)
    (p : 0 ≤ K) (o : D.C.order = l ++ m) (t : ∀ i ∈ l, i ∉ A)
    (g : RangeOK B N J) (amp : Ample B) (rn : R ≤ N) (q₀ : 0 ≤ q)
    (edges : ∀ i, D.C₀.edge i ∈ G.edges) (w : D.accessible C B J r H R q (l ++ v))
    (fc : (D.marked.card:ℝ) ≤ F)
    (full : D.B = univ) (fixed : FixedBy A W) (nw : Network (W D.w)) :
    (joint D.p).cond (observe D.C D.P D.Q D.y A) D.w
      (fun w => sqRow (W w) (turn D.C w) D.marked D.x) ≤ rowError X B J r R K low F := by
  let f := netRow (W D.w) D.period D.marked D.x
  have x : ∀ y ∉ D.unseen, f y = 0 := by
    rw [D.unread_eq full]
    exact fun y r => ite_eq_right r
  refine le_trans ?_ (D.cond_row A C a e z b c p o t g amp rn q₀ edges w fc f
    (nw.zero ..) (fun _ => nw.bound ..) x)
  apply Law.cond_mono
  intro u hu
  let E : Probe I X := {D with w := u}
  have a : E.cut = D.cut := congrArg (fun t => D.P ∪ t.1.1) hu
  simp only [sqRow,err,D.same_row A full fixed hu]
  exact (E.spatial_power f).trans_eq (congrArg (fun P => E.allPower P f E.truePerm) a)

/-- A single good realization can certify an upper bound for the entire
fiber. No measurability of the good event with respect to the observation
is required. -/
theorem charge_cells {Ω Ψ : Type} [Fintype Ω] (μ : Law Ω) (J : Ω → Ψ)
    (f : Ω → ℝ) (good : Ω → Prop) (p : ∀ x, 0 ≤ f x) {M : ℝ} (n : 0 ≤ M)
    (k : ∀ x, 0 < μ.mass x → good x → μ.cond J x f ≤ M) :
    μ.E (fun x => ind (good x) * f x) ≤ M := by
  rw [← μ.total J,← μ.const M]
  apply μ.mono_on
  intro x hx
  by_cases c : ∃ y, 0 < μ.mass y ∧ good y ∧ J y = J x
  · obtain ⟨y,u,b,e⟩ := c
    have r := k y u b
    rw [Law.cond,e] at r
    exact (μ.cond_mono J x (f := fun a => ind (good a)*f a)
      (g := f) (fun t _ => mul_le_of_le_one_left (p t) (ind_mem _).2)).trans r
  have t : μ.E (fun y => ind (J y = J x) * (ind (good y) * f y)) = 0 := by
    refine Eq.trans (μ.congr_on (g := fun _ => 0) ?_) (μ.const 0)
    intro y hy
    by_cases d : J y = J x
    · rw [ind_false (show ¬good y from fun r => c ⟨y,hy,r,d⟩),zero_mul,mul_zero]
    rw [ind_false d,zero_mul]
  rwa [Law.cond,t,zero_div]

theorem row_squares (S : Schedule I X) (P : Finset X) (x : X) (hx : x ∈ P)
    (z : 0 < low) (b : low ≤ 1/2) (c : Flags.Complete S G l K h)
    (p : 0 ≤ K) (o : S.order = l ++ m) (t : ∀ i ∈ l, i ∉ A)
    (g : RangeOK B N J) (amp : Ample B) (rn : R ≤ N) (q₀ : 0 ≤ q)
    (edges : ∀ i, S.edge i ∈ G.edges) (fc : (P.card:ℝ) ≤ F)
    (fixed : FixedBy A W) (nw : ∀ w, Network (W w)) (good : (I → Bool) → Prop)
    (u : ∀ w, good w → (Probe.mk S (Flags.rates low h) P univ x w).accessible
      C B J r H R q (l ++ v)) :
    (joint (Flags.rates low h)).E
      (fun w => ind (good w)*sqRow (W w) (turn S w) P x) ≤ rowError X B J r R K low F := by
  let E (w) : Probe I X := ⟨S,Flags.rates low h,P,univ,x,w⟩
  refine charge_cells _ (observe S (E h).P (E h).Q (E h).y A) _ _
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (rowError_nn ..) ?_
  intro w hw dw
  have y : (E w).marked = P := insert_eq_of_mem hx
  have l := (E w).one_row (F := F) A C hw rfl z b c p o t g amp rn q₀ edges (u w dw)
    (by rw [y]; exact fc) rfl fixed (nw w)
  rw [y] at l
  exact l


theorem mean_sq {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) :
    μ.E f ^ 2 ≤ μ.E (fun x => f x ^ 2) := by
  have a := μ.nonneg_E (f := fun x => (f x - μ.E f)^2) (fun _ => sq_nonneg _)
  simp only [sub_sq,Law.add,Law.sub,Law.const,Law.mul_const,Law.const_mul] at a
  linarith

theorem sum_abs {Y : Type} (P : Finset Y) (f : Y → ℝ) :
    (∑ x ∈ P, |f x|)^2 ≤ (P.card:ℝ) * ∑ x ∈ P, f x^2 := by
  simpa only [one_mul,one_pow,sq_abs,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℝ)) (fun x => |f x|)

def lossCost (X : Type) [Fintype X] (B J r R : ℕ) (K low F : ℝ) :=
  F * Real.sqrt (F * rowError X B J r R K low F)

theorem loss_bound (S : Schedule I X) (P : Finset X)
    (z : 0 < low) (b : low ≤ 1/2) (c : Flags.Complete S G l K h)
    (p : 0 ≤ K) (o : S.order = l ++ m) (t : ∀ i ∈ l, i ∉ A)
    (g : RangeOK B N J) (amp : Ample B) (rn : R ≤ N) (q₀ : 0 ≤ q)
    (edges : ∀ i, S.edge i ∈ G.edges) (fc : (P.card:ℝ) ≤ F)
    (fixed : FixedBy A W) (nw : ∀ w, Network (W w)) (good : (I → Bool) → Prop)
    (u : ∀ w, good w → ∀ x ∈ P, (Probe.mk S (Flags.rates low h) P univ x w).accessible
      C B J r H R q (l ++ v)) :
    (joint (Flags.rates low h)).E
      (fun w => ind (good w)*loss (W w) (turn S w) P) ≤ lossCost X B J r R K low F := by
  let μ := joint (Flags.rates low h)
  have d (x) (hx : x ∈ P) :
      μ.E (fun w => ind (good w) * ∑ y ∈ P, |err (W w) (turn S w) P x y|) ≤
      Real.sqrt (F * rowError X B J r R K low F) := by
    apply Real.le_sqrt_of_sq_le
    refine (mean_sq μ _).trans ?_
    have k := row_squares A C S P x hx z b c p o t g amp rn q₀ edges fc fixed nw good
      (fun w e => u w e x hx)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left k ((Nat.cast_nonneg _).trans fc))
    rw [← Law.const_mul]
    apply Law.mono
    intro w
    by_cases a : good w
    · rw [ind_true a,one_mul,one_mul]
      exact (sum_abs P _).trans (mul_le_mul_of_nonneg_right fc
        (sum_nonneg fun _ _ => sq_nonneg _))
    simp [a]
  unfold loss lossCost
  simp_rw [mul_sum] at d ⊢
  rw [Law.sum _ P (fun x w => ∑ y ∈ P, ind (good w)*|err (W w) (turn S w) P x y|)]
  refine (sum_le_sum d).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right fc (Real.sqrt_nonneg _)

end Probe
end Gap

end PD3
