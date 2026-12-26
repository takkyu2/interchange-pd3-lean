module

public import PD3.PulseFlip

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Contact Gap
namespace Pulse

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (S : Schedule I X) (p : I → Law Bool) (l : List I) (w : I → Bool)
  {x y a b : X} {i : I} {G : Ground X} {d q : ℝ}

open Two Splice

variable (P : Finset X) (test : (I → Bool) → Prop) (x y : X) (r : ℕ) (D : ℝ)
  {k j : ℕ} {pre : List I}

def output (x : X) (k : ℕ) := (turn S w)^[k+1] x

def offer (k j : ℕ) (i : I) :=
  allowed (turn S w) P (output S w x k) (output S w y j) ∧
    usable S l w (output S w x k) (output S w y j) i

def accept (k j : ℕ) (i : I) :=
  test w ∧ test (flip w i) ∧ offer S l w P x y k j i

def divisor (i : I) :=
  max D (max (total (flow S p l w) (turn S w) P)
    (total (flow S p l (flip w i)) (turn S (flip w i)) P))

def multiplier (i : I) := volume (turn S w) P ^ 2 / ((r:ℝ)^2 * divisor S p l w P D i)

def weight (k j : ℕ) (i : I) :=
  if accept S l w P test x y k j i then pay p w i * multiplier S p l w P r D i else 0

def rowSum :=
  ∑ k ∈ range r, ∑ j ∈ range r, ∑ i ∈ l.toFinset, weight S p l w P test x y r D k j i

omit [Fintype I] in
theorem undo (i : I) : flip (flip w i) i = w := flip_involution i w

theorem post {k j : ℕ} (o : S.order = pre ++ l) (a : i ∈ l)
    (h : usable S l w (output S w x k) (output S w y j) i) :
    Flip (turn S w) (turn S (flip w i)) ((turn S w)^[k] x) ((turn S w)^[j] y) :=
  realizes S l w o a (by unfold output at h; rwa [iterate_succ_apply',iterate_succ_apply'] at h)

theorem crossed (o : S.order = pre ++ l) (a : i ∈ l)
    (h : usable S l w (output S w x k) (output S w y j) i)
    (t : Ready (turn S w) r x y) (u : k < r) (v : j < r) :
    Cut (turn S w) (turn S (flip w i)) {x,y} x y k j := by
  obtain ⟨m,s,n⟩ := (ready_iff ..).mp t
  exact ⟨by simp,by simp,m,u.le.trans s,v.le.trans n,post S l w x y o a h⟩

theorem back (o : S.order = pre ++ l) (a : i ∈ l)
    (t : Ready (turn S w) r x y) (u : k < r) (v : j < r)
    (h : accept S l w P test x y k j i) :
    accept S l (flip w i) P test x y k j i ∧
      volume (turn S (flip w i)) P = volume (turn S w) P := by
  obtain ⟨l₀,m,n,z⟩ := h
  have c := crossed S l w x y r o a z t u v
  have f := n
  unfold output at f
  rw [iterate_succ_apply',iterate_succ_apply'] at f
  obtain ⟨p,e⟩ := reversible f c.flip
  refine ⟨⟨m,by rwa [undo],?_⟩,e⟩
  unfold offer output
  rw [iterate_succ_apply',iterate_succ_apply',c.front le_rfl,c.comm.front le_rfl]
  refine ⟨p,?_⟩
  rw [c.flip.left,c.flip.right]
  have z' := again S l w z
  unfold output at z'
  rwa [iterate_succ_apply',iterate_succ_apply'] at z'

theorem equal_scale (o : S.order = pre ++ l) (a : i ∈ l)
    (t : Ready (turn S w) r x y) (u : k < r) (v : j < r)
    (h : accept S l w P test x y k j i) :
    multiplier S p l (flip w i) P r D i = multiplier S p l w P r D i := by
  rw [multiplier,multiplier,(back S l w P test x y r o a t u v h).2,
    divisor,divisor,undo,max_comm (total _ (turn S (flip w i)) P)]

def Supported := ∀ w, test w → Ready (turn S w) r x y

theorem balance_weight (o : S.order = pre ++ l) (a : i ∈ l)
    (t : Supported S test x y r) (u : k < r) (v : j < r) :
    (joint p).mass w * weight S p l w P test x y r D k j i =
    (joint p).mass (flip w i) * weight S p l (flip w i) P test x y r D k j i := by
  by_cases h : accept S l w P test x y k j i
  · have s := t w h.1
    rw [weight,weight,ite_eq_left h,ite_eq_left (back S l w P test x y r o a s u v h).1,
      equal_scale S p l w P test x y r D o a s u v h,← mul_assoc,balance, mul_assoc]
  have b : ¬accept S l (flip w i) P test x y k j i := by
    intro d
    have g := (back S l _ P test x y r o a (t _ d.1) u v d).1
    rw [undo] at g
    contradiction
  simp [weight,h,b]

theorem weighted_reversal (o : S.order = pre ++ l) (t : Supported S test x y r)
    (F J : (I → Bool) → ℝ)
    (e : ∀ w k j i, k < r → j < r → i ∈ l → accept S l w P test x y k j i →
      F w = J (flip w i)) :
    (joint p).E (fun w => rowSum S p l w P test x y r D * F w) =
      (joint p).E (fun w => rowSum S p l w P test x y r D * J w) := by
  have h k j i (hk : k < r) (hj : j < r) (hi : i ∈ l) :
      (joint p).E (fun w => weight S p l w P test x y r D k j i * F w) =
      (joint p).E (fun w => weight S p l w P test x y r D k j i * J w) := by
    unfold Law.E
    rw [← Equiv.sum_comp (flip_involution i).toPerm (fun w => (joint p).mass w *
      (weight S p l w P test x y r D k j i * J w))]
    apply sum_congr rfl
    intro w _
    simp only [Involutive.coe_toPerm,← mul_assoc]
    rw [← balance_weight S p l w P test x y r D o hi t hk hj]
    by_cases h : accept S l w P test x y k j i
    · rw [e w k j i hk hj hi h]
    simp [weight,h]
  simp only [rowSum,sum_mul,Law.sum]
  exact sum_congr rfl fun k hk => sum_congr rfl fun j hj => sum_congr rfl
    fun i hi => h k j i (mem_range.mp hk) (mem_range.mp hj) (List.mem_toFinset.mp hi)


end Pulse

end PD3
