module

public import PD3.DelayedFlow
public import PD3.CutTrace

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



def slit (h : I → Bool) (T : Finset X) :=
  T.biUnion fun x => ((Flags.incident D.C x).filter (fun i => h i = true)).image
    (fun i => (i,x))

omit [Fintype X] in
theorem in_slit (T : Finset X) (z : I × X) :
    z ∈ D.slit h T ↔ z.2 ∈ T ∧ (D.C.edge z.1).Touch z.2 ∧ h z.1 = true := by
  obtain ⟨i,x⟩ := z
  simp [slit,Flags.incident,and_assoc,and_left_comm,and_comm]

def primitive (T : Finset X) (a : I → ℝ) :=
  ∃ f : X → ℝ, ∀ i, (D.C.edge i).x ∉ T ∨ (D.C.edge i).y ∉ T →
    a i = f (D.C.edge i).y - f (D.C.edge i).x

namespace Window
variable {D} (v : D.Window G l h K low)
include v

omit [Fintype X] in
theorem slit_card (T : Finset X) : ((D.slit h T).card : ℝ) ≤ T.card * K := by
  unfold slit
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_card_nsmul _ _ K (fun x _ => (Nat.cast_le.mpr card_image_le).trans
    (v.complete.2 x))).trans_eq (nsmul_eq_mul ..)

theorem active_blend {w : I → Bool} (p : 0 < (joint D.p).mass w) (i : I)
    (k : blend D.locked D.w w i = true) : h i = true := by
  have a := v.active
  unfold Active at a
  rw [v.rates] at p a
  unfold blend at k
  split at k
  · exact Flags.status a k
  · exact Flags.status p k


theorem slit_exact {T : Finset X} {a : I → ℝ} (s : D.primitive T a) :
    ExactOff D.bare D.p (D.cut ∪ D.slit h T) (GateCharge.spatial D.C₀ a) := by
  obtain ⟨f,b⟩ := s
  refine ⟨fun z => -f z.2,?_⟩
  intro w p z x _
  have e := mt (mem_union_right D.cut) x
  obtain ⟨i,y⟩ := z
  rw [D.in_slit] at e
  change GateCharge.spatial D.C₀ a (i,y) (D.C₀.perm (blend D.locked D.w w) (i,y)) =
    -f y - -f (D.C₀.perm (blend D.locked D.w w) (i,y)).2
  cases l : blend D.locked D.w w i
  · simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed,Circuit.action,l]
  by_cases d : (D.C.edge i).Touch y
  · have k : y ∉ T := fun g => e ⟨g,d,v.active_blend p i l⟩
    rcases d with rfl|rfl
    · have t := b i (Or.inl k)
      simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed,Circuit.action,l,
        show D.C₀.edge i = D.C.edge i from rfl,(D.C.edge i).ne,t]
      ring
    · have t := b i (Or.inr k)
      simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed,Circuit.action,l,
        show D.C₀.edge i = D.C.edge i from rfl,(D.C.edge i).ne.symm,t]
      ring
  rw [D.C₀.fixed _ _ _ d]
  simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed]



theorem trace_mask (g : I × X → I × X → ℝ) :
    traceFlow D.bare D.p D.cut g = traceFlow D.bare D.p D.cut (mask D.unmarked g) := by
  refine (joint D.p).congr fun w => sum_congr rfl fun z _ => ?_
  by_cases k : z ∈ D.unmarked
  · rw [entry_pin (D.bare_grounded v.active) (mem_union_right D.P k)]
    simp
  simp [row,mask,k]

theorem masked_exact {T : Finset X} {a : I → ℝ} (s : D.primitive T a) :
    ExactOff D.bare D.p (D.cut ∪ D.slit h T)
      (mask D.unmarked (GateCharge.spatial D.C₀ a)) := by
  obtain ⟨f,t⟩ := v.slit_exact s
  refine ⟨f,fun w p z e d => ?_⟩
  have k : z ∉ D.unmarked := fun r => e (mem_union_left _ (mem_union_right _ r))
  simpa only [row,mask,k,↓reduceIte] using t w p z e d


end Window
end Probe
end Gap

end PD3
