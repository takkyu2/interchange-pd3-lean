module

public import PD3.RewindPair

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Rewind
open Current Current.PeriodFlow

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]

variable {p : I → Law Bool} {q : ℝ} (a : ∀ i, (p i).mass true = q)

def risk (p : I → Law Bool) (A : (I → Bool) → Prop) :=
  (joint p).E fun w => ind (A w) * size w

theorem risk_union {J : Type} (S : Finset J) (A : (I → Bool) → Prop)
    (B : J → (I → Bool) → Prop) (h : ∀ w, A w → ∃ i ∈ S, B i w)
    {M : ℝ} (c : ∀ i ∈ S, risk p (B i) ≤ M) :
    risk p A ≤ (S.card:ℝ) * M := by
  refine le_trans (b := ∑ i ∈ S, risk p (B i)) ?_
    ((sum_le_card_nsmul _ _ _ c).trans_eq (nsmul_eq_mul ..))
  unfold risk
  rw [← Law.sum]
  apply Law.mono
  intro w
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have n (i : J) (_ : i ∈ S) : 0 ≤ ind (B i w) := by unfold ind; split <;> norm_num
  by_cases e : A w
  · obtain ⟨i,hi,bi⟩ := h w e
    exact (ind_mono fun _ => bi).trans (single_le_sum n hi)
  rw [ind_false e]
  exact sum_nonneg n

def double (l : List I) (w : I → Bool) := 1 < (l.filter w).length

def fee (I : Type) [Fintype I] (q : ℝ) := q^2 * ((Fintype.card I:ℝ)*q + 2)

omit [DecidableEq I] [Fintype I] in
theorem two {l : List I} (d : l.Nodup) {w : I → Bool} (a : double l w) :
    ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ w i = true ∧ w j = true := by
  unfold double at a
  have y := d.filter w
  match e : l.filter w with
  | [] => simp [e] at a
  | [_] => simp [e] at a
  | i::j::u =>
    have b := List.mem_filter.mp (show i ∈ l.filter w by simp [e])
    have c := List.mem_filter.mp (show j ∈ l.filter w by simp [e])
    rw [e] at y
    exact ⟨i,b.1,j,c.1,fun h => (List.nodup_cons.mp y).1 (by simp [h]),b.2,c.2⟩

include a in
theorem double_risk {l : List I} (d : l.Nodup) (n : 0 ≤ q) :
    risk p (double l) ≤ (l.length:ℝ)^2 * fee I q := by
  let M := fee I q
  have m : 0 ≤ M := by unfold M fee; positivity
  let U := l.toFinset
  let B := fun (i j : I) (w : I → Bool) => i ≠ j ∧ w i = true ∧ w j = true
  have c (i j : I) : risk p (B i j) ≤ M := by
    by_cases e : i = j
    · simp [risk,B,e,m]
    refine le_trans (le_of_eq ?_) (forced_pair a e)
    apply Law.congr
    intro w
    simp [B,e,ind]
    split_ifs <;> simp_all
  have f : (U.card:ℝ) ≤ l.length := Nat.cast_le.mpr l.toFinset_card_le
  rw [pow_two,mul_assoc]
  exact (risk_union U _ (fun i w => ∃ j ∈ U, B i j w)
    (fun w hw => by simpa [U,B] using two d hw)
    (fun i _ => risk_union U _ (B i) (fun _ e => e) (fun j _ => c i j))).trans
    (mul_le_mul f (mul_le_mul_of_nonneg_right f m) (by positivity) (by positivity))


def bad (L : List (List I)) (w : I → Bool) := ∃ l ∈ L, double l w

include a in
theorem sweep_risk {L : List (List I)} (d : L.flatten.Nodup) (n : 0 ≤ q)
    {b : ℕ} (e : ∀ l ∈ L, l.length = b) :
    risk p (bad L) ≤ L.length * ((b:ℝ)^2 * fee I q) := by
  have h (l : List I) (i : l ∈ L.toFinset) : risk p (double l) ≤ (b:ℝ)^2 * fee I q := by
    have u := List.mem_toFinset.mp i
    rw [← e l u]
    exact double_risk a ((List.nodup_flatten.mp d).1 _ u) n
  exact (risk_union L.toFinset _ double (fun w hw => by simpa [bad] using hw) h).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr L.toFinset_card_le)
      (by unfold fee; positivity))

include a in
theorem biased {L : List (List I)} (σ : Equiv.Perm I) (F : (I → Bool) → ℝ)
    (v : ∀ w, |F w| ≤ 2 * size w) (e : ∀ w, ¬ bad L w → F (w ∘ σ) = -F w) :
    |(joint p).E F| ≤ 2 * risk p (bad L) := by
  have h (w : I → Bool) :
      |F w + F (w ∘ σ)| ≤ 4 * (ind (bad L w) * size w) := by
    by_cases u : bad L w
    · have k := (abs_add_le (F w) (F (w ∘ σ))).trans (add_le_add (v w) (v _))
      rw [size_relabel] at k
      rw [ind_true u,one_mul]
      linarith
    simp [e w u,ind_false u]
  have z := (Resol.abs_average (joint p) _).trans ((joint p).mono h)
  rw [Law.add,relabel a σ F,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),Law.const_mul] at z
  unfold risk
  linarith only [z]


end Rewind
end Gap

end PD3
