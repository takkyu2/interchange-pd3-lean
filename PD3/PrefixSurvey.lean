module

public import PD3.SpanMean

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}

theorem with_tip {S : Type*} [Fintype S] [DecidableEq S] {π : Equiv.Perm S}
    {P U : Finset S} {x : S} (e : P ⊆ U) (a : x ∈ P) :
    screen π (insert (Current.tip π U x) P) {x} = readSet π P U x := by
  let t := Current.tip π U x
  let A := insert t P
  have h : A ⊆ U := insert_subset (tip_pin (pin_live _ (e a))) e
  have b : Live π P t := by
    have v (j : ℕ) : Live π P (π^[j] x) := by
      induction j with
      | zero => exact pin_live _ a
      | succ j ih => rw [iterate_succ_apply',live_iff]; exact ih
    exact v (lag π U x+1)
  have d : dead π A = dead π P := by
    ext z
    rw [mem_dead,mem_dead]
    apply not_congr
    constructor
    · rintro ⟨k,i⟩
      rcases mem_insert.mp i with r|r
      · have q : Live π P (π^[k] (π z)) := r.symm ▸ b
        clear i r
        induction k with
        | zero => exact (live_iff ..).mp q
        | succ k ih => rw [iterate_succ_apply',live_iff] at q; exact ih q
      exact ⟨k,r⟩
    exact fun ⟨k,i⟩ => ⟨k,mem_insert_of_mem i⟩
  have i : lag π A x = lag π U x := by
    exact le_antisymm (lag_le (mem_insert_self ..))
      (lag_le (h (Live.mem (pin_live π (mem_insert_of_mem a)))))
  change screen π A {x} = _
  rw [screen,readSet,d,singleton_biUnion,inputs,i]
  rfl

/-- Pin the actual tip. This freezes precisely the rows already read,
while the target set of the hit function is left unchanged. -/
def prefixSurvey : Survey I X :=
  ⟨{ D with A := insert D.z.2 D.A },{D.y}⟩

theorem prefix_chosen : D.prefixSurvey.chosen = {D.y} :=
  inter_eq_right.mpr (singleton_subset_iff.mpr (start ..))

theorem prefix_pins (e : D.z ∉ D.P) :
    D.prefixSurvey.P = insert D.z D.P := by
  have d := (far D.C D.A D.B D.x D.w e).1
  ext u
  change u ∈ pins D.C (insert D.z.2 D.A) D.x ↔ _
  obtain ⟨i,x⟩ := u
  simp only [P,pins,in_face,mem_insert]
  constructor
  · rintro ⟨a,b|b|b⟩
    · exact .inr ⟨a,.inl b⟩
    · exact .inl (Prod.ext (a.trans d.symm) b)
    exact .inr ⟨a,.inr b⟩
  rintro (H|⟨a,b|b⟩)
  · exact ⟨(congrArg Prod.fst H).trans d,.inr (.inl (congrArg Prod.snd H))⟩
  · exact ⟨a,.inl b⟩
  exact ⟨a,.inr (.inr b)⟩

theorem prefix_read (e : D.z ∉ D.P) :
    D.prefixSurvey.hiddenRows = D.read := by
  rw [Survey.hiddenRows,D.prefix_chosen,D.prefix_pins e]
  exact with_tip (π := D.C₀.perm D.w) (P := D.P) (U := D.Q)
    subset_union_left (start D.C D.A D.x)

theorem prefix_net (e : D.z ∉ D.P) :
    D.prefixSurvey.frozen = D.net := by
  rw [Survey.frozen,Survey.hiddenBits,D.prefix_read e]
  rfl

variable {C : Chart 3 N G} {q : ℝ} {s : X → X} {d t : ℕ}

theorem clipped_idle (a : D.Active) (e : D.z ∉ D.P)
    (v : D.prefixSurvey.Window G l h K low) :
    D.prefixSurvey.Idle h (fun u => min (D.h D.z) (D.h u)) := by
  have i : D.prefixSurvey.Idle h D.h := by
    refine ⟨D.i₀,fun i x g _ b => v.idle_step D.h _ _ ?_ b⟩
    rw [D.prefix_net e]
    exact D.harm a g
  exact Idle.map D.prefixSurvey.toProbe i (min (D.h D.z))

theorem clipped_work (a : D.Active) (e : D.z ∉ D.P) :
    D.prefixSurvey.bareWork (fun u => min (D.h D.z) (D.h u)) ≤ 2 * D.h D.z := by
  rw [Survey.bareWork,D.prefix_net e]
  exact hit_dissipation (D.grounded a) D.y (D.h_unit a D.z).1

open Layout

/-- After exposing the prefix up to escape, the price is inverse
distance. The pin set must contain a spanning set of the same size. -/
theorem sharp_exit (e : D.z ∉ D.P) (x : D.x ∉ D.A)
    (a : D.prefixSurvey.Layout C B J j R r q l s)
    (v : D.prefixSurvey.Window G l h K low) (top : Moving.Top N t)
    (b : ball G D.x (2*d) ⊆ D.B) {U : Finset X} (g : Spans G d U)
    (y : U.Nonempty) (w : U ⊆ D.A) (j₀ : r ≤ d) (dn : d ≤ N) :
    d * D.h D.z ≤ 8 * anchorLoss B j R r t K low := by
  have z := anchor_nonneg B j R r t v.positive v.bound
  have act : D.Active := v.active
  rcases (D.h_unit act D.z).1.eq_or_lt with f|f
  · rw [← f,mul_zero]; positivity
  let u := fun p => min (D.h D.z) (D.h p)
  have high (x : X) (g : x ∈ D.high) :
      ∃ i, (i,x) ∉ D.prefixSurvey.hiddenRows ∧ D.h D.z = u (i,x) := by
    obtain ⟨i,k,h⟩ := D.high_value e g
    exact ⟨i,by rwa [D.prefix_read e],(min_eq_left h).symm⟩
  have low' (z : X) (i : z ∈ U) :
      ∃ j, (j,z) ∉ D.prefixSurvey.hiddenRows ∧ 0 = u (j,z) := by
    obtain ⟨i,k⟩ := D.external_zero act (w i) x
    refine ⟨D.i₀,by rwa [D.prefix_read e],?_⟩
    change 0 = min (D.h D.z) (D.h₀ z)
    rw [k,min_eq_right f.le]
  have m := a.span_gap v u top (D.clipped_idle act e v)
    (D.high_spans C v.edges b e) (D.high_nonempty e act f) high g y low' j₀ dn
  have E := mul_le_mul_of_nonneg_left (D.clipped_work act e)
    (by positivity : 0 ≤ 4 * anchorLoss B j R r t K low)
  apply (mul_le_mul_iff_left₀ f).mp
  linarith only [m,E]

end Probe
end Gap

end PD3
