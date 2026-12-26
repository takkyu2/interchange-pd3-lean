module

public import PD3.Red
public import PD3.VariationSum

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

open Alarm
variable {N B J r R H : ℕ} (C : Chart 3 N G) {q : ℝ}

theorem intermediate (f : ℕ → ℕ)
    (a : ∀ i, f i ≤ f (i+1)+1 ∧ f (i+1) ≤ f i+1) {k : ℕ} (n : ℕ)
    (c : min (f 0) (f n) ≤ k) (d : k ≤ max (f 0) (f n)) :
    ∃ j ≤ n, f j = k := by
  induction n with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ n ih =>
    by_cases h : f (n+1) = k
    · exact ⟨_,le_rfl,h⟩
    have l := a n
    obtain ⟨j,hj,e⟩ := ih (by omega) (by omega)
    exact ⟨j,by omega,e⟩

include C in
theorem span_list (f : ℕ → X)
    (a : ∀ x i, G.dist x (f i) ≤ G.dist x (f (i+1))+1 ∧
      G.dist x (f (i+1)) ≤ G.dist x (f i)+1) (n : ℕ)
    (e : 2*r < G.dist (f 0) (f n)) :
    Spans G r ((range (n+1)).image f) := by
  intro x hx k hk
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have u := mem_range.mp hj
  have l := C.across (le_refl (G.dist (f j) (f 0))) (le_refl (G.dist (f j) (f n)))
  let d i := G.dist (f j) (f i)
  have b : d j = 0 := G.self _
  have p : 2*r < d 0+d n := e.trans_le l
  by_cases g : k ≤ d 0
  · obtain ⟨z,v,m⟩ := intermediate d (a (f j)) (k := k) j (by omega) (by omega)
    exact ⟨_,mem_image.mpr ⟨z,mem_range.mpr (by omega),rfl⟩,m⟩
  obtain ⟨z,v,m⟩ := intermediate d (a (f j)) (k := k) n (by omega) (by omega)
  exact ⟨_,mem_image.mpr ⟨z,mem_range.mpr (by omega),rfl⟩,m⟩

omit [Fintype X] in
theorem true_step (e : ∀ i, D.C₀.edge i ∈ G.edges)
    (z : I × X) (x : X) :
    G.dist x z.2 ≤ G.dist x (D.truePerm z).2 + 1 ∧
    G.dist x (D.truePerm z).2 ≤ G.dist x z.2 + 1 := by
  obtain ⟨i,y⟩ := z
  change G.dist x y ≤ G.dist x (D.C₀.action D.w i y) + 1 ∧
    G.dist x (D.C₀.action D.w i y) ≤ G.dist x y + 1
  by_cases b : (D.C₀.edge i).Touch y
  · rcases b with rfl|rfl <;> cases d : D.w i
    · simp [Circuit.action,d]
    · simpa [Circuit.action,d] using G.step x _ (e i)
    · simp [Circuit.action,d]
    · simpa [Circuit.action,d,and_comm] using G.step x _ (e i)
  have t : D.C₀.action D.w i y = y := congrArg Prod.snd (D.C₀.fixed D.w i y b)
  simp [t]

omit [Fintype X] in
theorem spatial_inj : Injective (D.C.spatial D.w) := by
  intro x y e
  have g := (D.C.repeat_period D.w 1 x).trans
    ((show (_, (D.C.spatial D.w)^[1] x) = (D.i₀,(D.C.spatial D.w)^[1] y) by
      simp [e]).trans (D.C.repeat_period D.w 1 y).symm)
  exact (Prod.mk.inj (D.truePerm.injective.iterate _ g)).2

def period : Equiv.Perm X := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp D.spatial_inj)
abbrev marked := insert D.x D.A
abbrev unseen := (slice D.i₀ D.read)ᶜ

theorem reaches_pin {x : X} (g : (D.i₀,x) ∉ D.unmarked) :
    ∃ n, (D.C.spatial D.w)^[n] x ∈ D.marked := by
  obtain ⟨k,h⟩ := not_not.mp (mt mem_dead.mpr g)
  rw [← iterate_succ_apply] at h
  obtain ⟨z,hz,eq⟩ := mem_image.mp h
  obtain ⟨n,_,w⟩ := first_phase D.C D.w eq.symm
  exact ⟨n,w.symm ▸ hz⟩

theorem hits_zero (t : ∀ z ∈ D.cut, u z = 0) (x : X) :
    ∃ n, D.potentialAt u ((D.C.spatial D.w)^[n] x) = 0 := by
  by_cases d : (D.i₀,x) ∈ D.unmarked
  · exact ⟨0,t _ (mem_union_right _ d)⟩
  obtain ⟨n,h⟩ := D.reaches_pin d
  exact ⟨n,t _ (mem_union_left _ ((in_face ..).mpr ⟨rfl,h⟩))⟩

theorem before_pin {x : X} (h : x ∈ D.unseen) {n : ℕ}
    (g : ∀ j ≤ n, (D.C.spatial D.w)^[j] x ∉ D.marked) :
    (D.i₀,(D.C.spatial D.w)^[n] x) ∉ D.read := by
  have r (k) (l : k ≤ Fintype.card I * n) : D.truePerm^[k] (D.i₀,x) ∉ D.read := by
    induction k with
    | zero => exact mt (in_slice ..).mpr (mem_compl.mp h)
    | succ k ih =>
      rw [iterate_succ_apply']
      intro e
      apply ih (by omega)
      refine Current.read_prev e ?_
      change D.truePerm (D.truePerm^[k] (D.i₀,x)) ≠ D.y
      rw [← iterate_succ_apply' D.truePerm]
      intro eq
      obtain ⟨j,hj,b⟩ := first_phase D.C D.w eq
      have p : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨D.i₀⟩
      exact g j (Nat.le_of_mul_le_mul_left (hj ▸ l) p) (mem_insert.mpr (.inl b))
  rw [← D.C.repeat_period D.w]
  exact r _ le_rfl

def delay (r : ℕ) := (4*r+1)^3

include C in
theorem escape_ball {x : X} (h : x ∈ D.unseen)
    (g : ∀ j ≤ delay r, (D.C.spatial D.w)^[j] x ∉ D.marked) :
    ∃ n ≤ delay r, 2*r < G.dist x ((D.C.spatial D.w)^[n] x) := by
  have e := D.reaches_pin (x := x) (fun a =>
    mem_compl.mp h ((in_slice ..).mpr (mem_union_left _ a)))
  have f := Nat.find_spec e
  have b : delay r < Nat.find e := lt_of_not_ge (fun l => g _ l f)
  have i := segment_inj (D.C.spatial D.w) x (· ∈ D.marked) (Nat.find e) f
    (fun _ a => Nat.find_min e a)
  by_contra! u
  have w : (range (delay r+1)).image (fun j => (D.C.spatial D.w)^[j] x) ⊆
      ball G x (2*r) := by
    exact image_subset_iff.mpr fun j hj => mem_ball.mpr (u j (Nat.le_of_lt_succ (mem_range.mp hj)))
  have v := (card_le_card w).trans (C.ball_card _ _)
  rw [card_image_of_injOn (i.mono (coe_subset.mpr (range_mono b))),card_range,
    show 2*(2*r) = 4*r by omega] at v
  exact Nat.not_succ_le_self _ v


def accessible (C : Chart 3 N G) (B J r H R : ℕ) (q : ℝ) (l : List I) :=
  Frequent G r H (red C B J R (expanded D G R q l))

theorem visit (g : RangeOK B N J) (a : 0 ≤ q)
    (e : ∀ i, D.C₀.edge i ∈ G.edges) (b : D.accessible C B J r H R q l)
    (x : X) (hx : x ∈ D.unseen) :
    ∃ k ≤ delay r, (D.C.spatial D.w)^[k] x ∈ D.marked ∨
      ∃ y, ¬C.irregular B J R (D.walls l) y ∧
      (D.C.spatial D.w)^[k] x ∉ D.walls l ∧ G.dist y ((D.C.spatial D.w)^[k] x) ≤ R := by
  by_cases p : ∃ k ≤ delay r, (D.C.spatial D.w)^[k] x ∈ D.marked
  · obtain ⟨k,h,t⟩ := p
    exact ⟨k,h,.inl t⟩
  push Not at p
  obtain ⟨n,hn,v⟩ := D.escape_ball C hx p
  let f := fun j => (D.truePerm^[j] (D.i₀,x)).2
  let M := Fintype.card I
  have u : 2*r < G.dist (f 0) (f (M*n)) := by
    unfold f M truePerm
    rw [D.C.repeat_period]
    exact v
  have s := span_list C f (fun z j => by
    unfold f; rw [iterate_succ_apply']; exact D.true_step e _ z) _ u
  obtain ⟨y,hy,_,t⟩ := b _ s _ (mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have m : 0 < M := Fintype.card_pos_iff.mpr ⟨D.i₀⟩
  have i' := Nat.le_of_lt_succ (mem_range.mp hi)
  have k : i/M ≤ delay r :=
    (Nat.le_of_mul_le_mul_left ((Nat.mul_div_le _ _).trans i') m).trans hn
  have d : (D.truePerm^[i%M] (D.i₀,(D.C.spatial D.w)^[i/M] x)).2 = f i := by
    rw [← D.C.repeat_period,← iterate_add_apply,Nat.mod_add_div]
  obtain ⟨j,w⟩ := safe_path C D g a e (Nat.mod_lt _ m) d t
  refine ⟨i/M,k,.inr ⟨_,red_free C (walls_sub D _) t,?_,j⟩⟩
  exact fun c => (mem_filter.mp c).2.elim
    (D.before_pin hx fun j hj => p j (hj.trans k)) (fun n => n w)


end Probe
end Gap

end PD3
