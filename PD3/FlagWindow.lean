module

public import PD3.FlagTail
public import Toth34.Schedule

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers
namespace Flags

variable {I : Type} [DecidableEq I] [Fintype I] {p q : ℝ}

open Real
variable {X : Type} [Fintype X] [DecidableEq X] {G : Ground X}
    (C : Schedule I X)

theorem sum_mark {U : Type} (S : Finset U) (f : U → Prop) [DecidablePred f] :
    ∑ i ∈ S, ind (f i) = (S.filter f).card := by
  rw [← sum_boole]
  exact sum_congr rfl fun i _ => by by_cases a : f i <;> simp [a]

def incident (x : X) := univ.filter (fun i => (C.edge i).Touch x)
def opportunities (l : List I) (e : Bond X) := l.toFinset.filter (fun i => C.edge i = e)

def Complete (G : Ground X) (l : List I) (K : ℝ) (h : I → Bool) :=
  (∀ e ∈ G.edges, ∃ i ∈ l, C.edge i = e ∧ h i = true) ∧
    ∀ x, (count (incident C x) h:ℝ) ≤ K

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem total (L : List (List I)) (l : ∀ i ∈ L, G.Sweep C.edge i)
    (n : L.flatten.Nodup) (f : Bond X → ℝ) :
    (∑ i ∈ L.flatten.toFinset, f (C.edge i)) = L.length * (∑ e ∈ G.edges, f e) := by
  rw [List.sum_toFinset _ n]
  clear n
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.flatten_cons,List.map_append,List.sum_append,(l t (by simp)).sum f,
      ih (fun i hi => l i (by simp [hi])),List.length_cons,Nat.cast_succ]
    ring

omit [DecidableEq X] [Fintype X] in
theorem per_site (L : List (List I)) (l : ∀ i ∈ L, G.Sweep C.edge i)
    (o : C.order = L.flatten) (x : X) : (incident C x).card ≤ L.length * 8 := by
  have n : L.flatten.Nodup := o ▸ C.nodup
  have e : L.flatten.toFinset = univ := by
    rw [← o]
    exact eq_univ_of_forall fun i => List.mem_toFinset.mpr (C.all i)
  have z := total C L l n (fun e => ind (e.Touch x))
  rw [e] at z
  have a : ((incident C x).card:ℝ) = L.length*((G.edges.filter fun e => e.Touch x).card:ℝ) := by
    unfold incident
    simpa only [sum_mark] using z
  exact_mod_cast a.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (G.degree x))
    (Nat.cast_nonneg _))

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem per_edge (W : List (List I)) (w : ∀ i ∈ W, G.Sweep C.edge i)
    (n : W.flatten.Nodup) {e : Bond X} (u : e ∈ G.edges) :
    (opportunities C W.flatten e).card = W.length := by
  have z := total C W w n (fun a => ind (a = e))
  have k : (∑ a ∈ G.edges, ind (a = e)) = 1 := by simp [ind,u]
  rw [k,mul_one] at z
  have a : ((opportunities C W.flatten e).card:ℝ) = W.length := by
    unfold opportunities
    simpa only [sum_mark] using z
  exact_mod_cast a

omit [Fintype X] [Fintype I] [DecidableEq X] in
theorem picked {e : Bond X} {l : List I} {h : I → Bool}
    (d : count (opportunities C l e) h ≠ 0) :
    ∃ i ∈ l, C.edge i = e ∧ h i = true := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero d)
  have t := mem_filter.mp hi
  have y := mem_filter.mp t.1
  exact ⟨i,List.mem_toFinset.mp y.1,y.2,t.2⟩

def risk (G : Ground X) (d s p : ℝ) :=
  (G.edges.card:ℝ)*exp (-(d/p)/2) + (Fintype.card X:ℝ)*exp (-(32*s/p)/2)

omit [DecidableEq X] in
theorem regular {d s : ℝ} (hq : 0 ≤ q) (hp : 0 < p) (b : q ≤ p)
    (L W : List (List I)) (l : ∀ i ∈ L, G.Sweep C.edge i)
    (o : C.order = L.flatten) (w : ∀ i ∈ W, G.Sweep C.edge i) (n : W.flatten.Nodup)
    (hs : L.length*q ≤ s) (hd : d ≤ W.length*q) :
    (marks I q p).prob (fun h => ¬Complete C G W.flatten (32*s/p) h) ≤
      risk G d s p := by
  let μ := marks I q p
  let A := fun e h => count (opportunities C W.flatten e) h = 0
  let D := fun x h => 32*s/p < (count (incident C x) h:ℝ)
  have a := div_nonneg hq hp.le
  have c := (div_le_one hp).mpr b
  have a' (e) (he : e ∈ G.edges) : μ.prob (A e) ≤ exp (-(d/p)/2) := by
    refine (no_choice a c _).trans ?_
    rw [per_edge C W w n he,neg_mul,← mul_div_assoc,exp_le_exp]
    gcongr
  have b' (x : X) : μ.prob (D x) ≤ exp (-(32*s/p)/2) := by
    apply too_many a c
    rw [← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp.le
    have t : ((incident C x).card:ℝ) ≤ L.length*8 := by exact_mod_cast per_site C L l o x
    linarith only [hs,mul_le_mul_of_nonneg_right t hq]
  have a₁ := μ.prob_le_sum G.edges A (A := fun h => ∃ e ∈ G.edges, A e h)
    (fun _ v => v)
  have b₁ := μ.prob_le_sum univ D (A := fun h => ∃ x, D x h)
    (fun _ ⟨x,v⟩ => ⟨x,mem_univ _,v⟩)
  have c₁ := a₁.trans (sum_le_sum a')
  have d₁ := b₁.trans (sum_le_sum (fun x _ => b' x))
  rw [sum_const,nsmul_eq_mul] at c₁
  rw [sum_const,nsmul_eq_mul,card_univ] at d₁
  refine le_trans ?_ (add_le_add c₁ d₁)
  unfold Law.prob
  rw [← Law.add]
  refine μ.mono fun h => le_trans (ind_mono (B := (∃ e ∈ G.edges, A e h) ∨ ∃ x, D x h) ?_)
    (ind_or ..)
  intro bad
  by_contra g
  exact bad ⟨fun e he => picked C (fun t => g (Or.inl ⟨e,he,t⟩)),
    fun x => not_lt.mp fun v => g (Or.inr ⟨x,v⟩)⟩

end Flags

end PD3
