module

public import Toth34.SumOsc

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j r H : ℕ} (C : Chart 3 N G)


/-- A connected set of diameter at least 2r in a nearest-neighbor graph
meets every shell up to r around each of its own points. -/
def Spans (G : Ground X) (r : ℕ) (T : Finset X) :=
  ∀ x ∈ T, ∀ k ≤ r, ∃ y ∈ T, G.dist x y = k

def Frequent (G : Ground X) (r H : ℕ) (bad : X → Prop) :=
  ∀ T, Spans G r T → ∀ x ∈ T, ∃ y ∈ T, G.dist x y ≤ H ∧ ¬bad y

def Packed (G : Ground X) (H : ℕ) (U : Finset X) :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → H < G.dist x y

include C in
theorem packed_sparse {U : Finset X} (h : Packed G (2*B^j) U) (b : 0 < B)
    (k : U.card ≤ 2^j) : Sparse G B 8 U := by
  intro x i
  rcases le_total j i with e|e
  · apply (card_le_card inter_subset_left).trans
    exact k.trans ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 8) i).trans (Nat.le_mul_of_pos_left _ (by decide))))
  have g : (U ∩ ball G x (B^i)).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨yu,dy⟩ := mem_inter.mp hy
    obtain ⟨zu,dz⟩ := mem_inter.mp hz
    by_contra n
    have d := C.across (mem_ball.mp dy) (mem_ball.mp dz)
    have l := Nat.pow_le_pow_right b e
    have t := h _ yu _ zu n
    omega
  exact g.trans (show 0 < 6*8^i by positivity)

include C in
theorem extract {T : Finset X} {bad : X → Prop} (f : Frequent G r H bad)
    (w : Spans G r T) (n : T.Nonempty) {m : ℕ}
    (e : 10*H*m ≤ r) (p : 0 < H) :
    ∃ U ⊆ T, U.card = m ∧ Packed G (6*H) U ∧ ∀ x ∈ U, ¬bad x := by
  obtain ⟨z,hz⟩ := n
  have s (i : Fin m) : ∃ y ∈ T, ¬bad y ∧ G.dist z y ≤ 10*H*i.val + H ∧
      10*H*i.val ≤ G.dist z y + H := by
    obtain ⟨x,hx,r⟩ := w z hz _ ((Nat.mul_le_mul_left _ i.isLt.le).trans e)
    obtain ⟨y,hy,u,b⟩ := f T w x hx
    have a := C.triangle (le_refl (G.dist z y)) (by rwa [C.symm y x] : G.dist y x ≤ H)
    exact ⟨y,hy,b,C.triangle r.le u,r.ge.trans a⟩
  choose y hy h using s
  have d (i j : Fin m) (a : i < j) : 6*H < G.dist (y i) (y j) := by
    have l := (h i).2.1
    have u := (h j).2.2
    have g := C.triangle l (le_refl (G.dist (y i) (y j)))
    have b := Nat.mul_le_mul_left (10*H) (show i.val+1 ≤ j.val from a)
    rw [Nat.mul_add,Nat.mul_one] at b
    omega
  have b (i j) (a : i ≠ j) : 6*H < G.dist (y i) (y j) := by
    rcases lt_or_gt_of_ne a with h|h
    · exact d i j h
    rw [C.symm]
    exact d j i h
  have t : Injective y := by
    intro i j hij
    by_contra n
    have v := b i j n
    rw [hij,G.self] at v
    omega
  refine ⟨univ.image y,image_subset_iff.mpr (fun i _ => hy i),
    by rw [card_image_of_injective _ t,card_univ,Fintype.card_fin],?_,?_⟩
  · intro x hx z hz g
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact b _ _ (mt (congrArg y) g)
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact (h i).1

def axis (n : ℕ) : Coord 3 := fun _ => n

def diagonal (d : ℕ) := (range (2*d+1)).image (fun n => C.proj (axis n))

theorem diagonal_nonempty (d : ℕ) : (diagonal C d).Nonempty :=
  ⟨_,mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩⟩

theorem diagonal_size (d : ℕ) : (diagonal C d).card ≤ 2*d+1 :=
  card_image_le.trans_eq (card_range _)

omit [DecidableEq X] in
theorem along {x y : ℕ} (h : x ≤ y) (e : 2*y < N) :
    G.dist (C.proj (axis x)) (C.proj (axis y)) = y-x := by
  have s : Close (y-x) (axis x) (axis y) := by
    intro i
    rw [axis,axis,abs_le]
    omega
  apply (C.project s).antisymm
  have u := (C.local_iff s (by omega)).mp (le_refl _) 0
  simp only [axis,abs_le] at u
  omega

theorem diagonal_spans (h : 4*r < N) : Spans G r (diagonal C r) := by
  intro x hx k hk
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
  have t := mem_range.mp hn
  by_cases b : n ≤ r
  · refine ⟨_,mem_image.mpr ⟨n+k,mem_range.mpr (by omega),rfl⟩,?_⟩
    rw [along C (by omega) (by omega)]
    omega
  refine ⟨_,mem_image.mpr ⟨n-k,mem_range.mpr (by omega),rfl⟩,?_⟩
  rw [C.symm,along C (by omega) (by omega)]
  omega

open Relation

theorem shell_point {S : Type*} {E : S → S → Prop} {a b : S} (f : S → ℕ)
    (h : ∀ x y, E x y → f x ≤ f y + 1 ∧ f y ≤ f x + 1) (g : ReflTransGen E a b)
    {k : ℕ} (c : min (f a) (f b) ≤ k) (d : k ≤ max (f a) (f b)) :
    ∃ v, ReflTransGen E a v ∧ ReflTransGen E v b ∧ f v = k := by
  induction g with
  | refl => exact ⟨_,.refl,.refl,by omega⟩
  | @tail u v l e ih =>
    by_cases s : f v = k
    · exact ⟨v,l.tail e,.refl,s⟩
    have b := h _ _ e
    obtain ⟨w,r,t,y⟩ := ih (by omega) (by omega)
    exact ⟨w,r,t.tail e,y⟩

include C in
omit [DecidableEq X] in
theorem span_path {S : Type*} {E : S → S → Prop} {a b : S} (p : S → X)
    (h : ∀ x y, E x y → ∀ z, G.dist z (p x) ≤ G.dist z (p y) + 1 ∧
      G.dist z (p y) ≤ G.dist z (p x) + 1)
    (stop : ∀ z, ReflTransGen E b z → z = b)
    (e : 2*r < G.dist (p a) (p b)) (T : Finset X)
    (t : ∀ x, x ∈ T ↔ ∃ u, ReflTransGen E a u ∧ ReflTransGen E u b ∧ u ≠ b ∧ p u = x) :
    Spans G r T := by
  intro x hx k hk
  obtain ⟨u,g,l,n,rfl⟩ := (t _).mp hx
  let f := fun v => G.dist (p u) (p v)
  have m : f u = 0 := G.self _
  have y := C.across (le_refl (f a) : G.dist (p u) (p a) ≤ f a)
      (le_refl (f b) : G.dist (p u) (p b) ≤ f b)
  by_cases c : r < f b
  · obtain ⟨v,i,j,s⟩ := shell_point f (fun x y z => h x y z _) l
      (k := k) (by omega) (by omega)
    refine ⟨p v,(t _).mpr ⟨v,g.trans i,j,?_,rfl⟩,s⟩
    rintro rfl
    omega
  obtain ⟨v,i,j,s⟩ := shell_point f (fun x y z => h x y z _) g
    (k := k) (by omega) (by omega)
  by_cases b' : v = b
  · subst v
    exact False.elim (n (stop _ j))
  exact ⟨p v,(t _).mpr ⟨v,i,j.trans l,b',rfl⟩,s⟩

end Gap

end PD3
