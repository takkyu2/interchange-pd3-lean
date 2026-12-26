module

public import PD3.Lift
public import Mathlib.Data.List.GetD

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

/-- Ties are broken by a single fixed encoding of the orbit as a finite
set of signed triples. Ranks are numbered from 0. -/
def rankKey (C : Finset Loc) : ℕᵒᵈ ×ₗ ℕ := toLex (OrderDual.toDual C.card, Encodable.encode C)

@[instance_reducible] def rankOrder : LinearOrder (Finset Loc) :=
  LinearOrder.lift' rankKey fun _ _ h =>
    Encodable.encode_injective (congrArg (fun p : ℕᵒᵈ ×ₗ ℕ => (ofLex p).2) h)

def ranked (cs : Finset (Finset Loc)) : List (Finset Loc) :=
  letI : LinearOrder (Finset Loc) := rankOrder
  cs.sort rankOrder.le

def entry (cs : Finset (Finset Loc)) (i : ℕ) := (ranked cs).getD i ∅

theorem ranked_length (cs : Finset (Finset Loc)) : (ranked cs).length = cs.card := by
  let _ : LinearOrder (Finset Loc) := rankOrder
  exact length_sort rankOrder.le

theorem ranked_pairwise (cs : Finset (Finset Loc)) :
    List.Pairwise (fun A B => rankKey A ≤ rankKey B) (ranked cs) := by
  let _ : LinearOrder (Finset Loc) := rankOrder
  exact pairwise_sort cs rankOrder.le

theorem ranked_nodup (cs : Finset (Finset Loc)) : (ranked cs).Nodup := by
  let _ : LinearOrder (Finset Loc) := rankOrder
  exact sort_nodup cs rankOrder.le

theorem ranked_mem (cs : Finset (Finset Loc)) (C : Finset Loc) : C ∈ ranked cs ↔ C ∈ cs := by
  let _ : LinearOrder (Finset Loc) := rankOrder
  exact mem_sort rankOrder.le

theorem entry_get {cs : Finset (Finset Loc)} {i : ℕ} (hi : i < cs.card) :
    entry cs i = (ranked cs)[i]'(by rw [ranked_length]; exact hi) :=
  List.getD_eq_getElem _ _ _

theorem entry_mem {cs : Finset (Finset Loc)} {i : ℕ} (hi : i < cs.card) :
    entry cs i ∈ cs := by
  rw [entry_get hi,← ranked_mem]
  exact List.getElem_mem ..

theorem entry_zero {cs : Finset (Finset Loc)} {i : ℕ} (hi : cs.card ≤ i) :
    entry cs i = ∅ := List.getD_eq_default _ _ (by rwa [ranked_length])

theorem entry_anti (cs : Finset (Finset Loc)) : Antitone fun i => (entry cs i).card := by
  intro i j h
  dsimp only
  by_cases e : j < cs.card
  · have a : j < (ranked cs).length := by rwa [ranked_length]
    have b : i < (ranked cs).length := h.trans_lt a
    have p := (ranked_pairwise cs).rel_get_of_le
      (a := ⟨i,b⟩) (b := ⟨j,a⟩) (show i ≤ j from h)
    rw [entry_get e,entry_get (h.trans_lt e)]
    exact (Prod.Lex.le_iff'.mp p).1
  rw [entry_zero (le_of_not_gt e),card_empty]
  exact Nat.zero_le _

theorem rank_sum {M : Type*} [AddCommMonoid M] (cs : Finset (Finset Loc)) (f : Finset Loc → M) :
    ∑ i ∈ range cs.card, f (entry cs i) = ∑ C ∈ cs, f C := by
  refine sum_bij (fun i _ => entry cs i) (fun i hi => entry_mem (mem_range.mp hi))
    ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj h
    rw [entry_get (mem_range.mp hi),entry_get (mem_range.mp hj)] at h
    exact (ranked_nodup cs).getElem_inj_iff.mp h
  intro C hc
  obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp ((ranked_mem cs C).mpr hc)
  have e : i < cs.card := by rwa [← ranked_length]
  exact ⟨i,mem_range.mpr e,(entry_get e).trans h⟩

def cycleAt (s : ℝ) (n : ℕ) (ω : Ω) := entry (loops s n ω)

def lengthAt (s : ℝ) (n : ℕ) (ω : Ω) (i : ℕ) := (cycleAt s n ω i).card

def share (s : ℝ) (n : ℕ) (ω : Ω) (i : ℕ) := (lengthAt s n ω i:ℝ) / V n

theorem share_meas (s : ℝ) (n i : ℕ) : Measurable (fun ω => share s n ω i) :=
  measurable_obs s n fun cs _ _ => ((entry cs i).card:ℝ) / V n

theorem share_nonneg (s : ℝ) (n : ℕ) (ω : Ω) (i : ℕ) : 0 ≤ share s n ω i :=
  div_nonneg (Nat.cast_nonneg _) (V_pos n).le

theorem share_anti (s : ℝ) (n : ℕ) (ω : Ω) : Antitone (share s n ω) :=
  fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr (entry_anti _ h)) (V_pos n).le

theorem share_pad {s : ℝ} {n : ℕ} {ω : Ω} {i : ℕ} (hi : (loops s n ω).card ≤ i) :
    share s n ω i = 0 := by simp [share,lengthAt,cycleAt,entry_zero hi]

theorem share_sum (s : ℝ) (n : ℕ) (ω : Ω) :
    ∑ i ∈ range (loops s n ω).card, share s n ω i = 1 := by
  rw [show share s n ω = fun i => ((entry (loops s n ω) i).card:ℝ)/V n from rfl]
  rw [← sum_div,rank_sum _ (fun C => (C.card:ℝ)),← Nat.cast_sum,loops_card]
  exact div_self (V_pos n).ne'

theorem share_partial (s : ℝ) (n : ℕ) (ω : Ω) (K : ℕ) :
    ∑ i ∈ range K, share s n ω i ≤ 1 := by
  rcases le_total K (loops s n ω).card with h|h
  · exact (sum_le_sum_of_subset_of_nonneg (range_mono h)
      (fun _ _ _ => share_nonneg s n ω _)).trans_eq (share_sum s n ω)
  exact le_of_eq ((sum_subset (f := share s n ω) (range_mono h)
    (fun i _ hi => share_pad (not_lt.mp (mt mem_range.mpr hi)))).symm.trans (share_sum ..))

theorem share_bound (s : ℝ) (n : ℕ) (ω : Ω) (i : ℕ) :
    share s n ω i ≤ 1 / ((i:ℝ)+1) := by
  rw [le_div_iff₀ (by positivity),mul_comm,← Nat.cast_succ,← nsmul_eq_mul]
  have a := sum_le_sum (s := range (i+1))
    (fun j hj => share_anti s n ω (Nat.le_of_lt_succ (mem_range.mp hj)))
  rw [sum_const,card_range] at a
  exact a.trans (share_partial ..)

end PD3
