module

public import PD3.RewindFault

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Rewind
open Current Current.PeriodFlow

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]

omit [DecidableEq I] [Fintype I] in
theorem indexed {l : List I} (d : l.Nodup) (k : ∀ i, i ∈ l) : Bijective l.get :=
  ⟨fun _ _ => d.get_inj_iff.mp,fun i => List.mem_iff_get.mp (k i)⟩

omit [DecidableEq I] [Fintype I] in
theorem permute {l m : List I} (d : l.Nodup) (k : ∀ i, i ∈ l) (h : m.Perm l) :
    ∃ σ : Equiv.Perm I, l.map σ = m := by
  let u := Equiv.ofBijective l.get (indexed d k)
  let v := Equiv.ofBijective m.get (indexed (h.nodup_iff.mpr d) (fun i => h.mem_iff.mpr (k i)))
  let σ := u.symm.trans ((finCongr h.length_eq.symm).trans v)
  refine ⟨σ,List.ext_getElem (by simp [h.length_eq]) ?_⟩
  intro i hi hj
  rw [List.getElem_map]
  let j : Fin l.length := ⟨i,by simpa using hi⟩
  change σ (u j) = _
  simp only [σ,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

variable {Y : Type} {g : I → Y} {b : List Y} {L : List (List I)}

omit [DecidableEq I] [Fintype I] in
theorem sweeps (e : ∀ l ∈ L, l.map g = b) : L.flatten.map g = copies L.length b := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    rw [List.flatten_cons,List.map_append,e _ (by simp),ih (fun u hu => e _ (by simp [hu])),
      List.length_cons,copies.succ]

omit [DecidableEq I] [Fintype I] in
theorem reverse_perm (d : L.flatten.Nodup) (k : ∀ i, i ∈ L.flatten)
    (e : ∀ l ∈ L, l.map g = b) :
    ∃ σ : Equiv.Perm I, L.flatten.map σ = L.reverse.flatten ∧ g ∘ σ = g := by
  obtain ⟨σ,u⟩ := permute d k L.reverse_perm.flatten
  have r : L.reverse.flatten.map g = L.flatten.map g := by
    rw [sweeps (b := b) (fun l hl => e l (by simpa using hl)),List.length_reverse,sweeps e]
  refine ⟨σ,u,funext fun i => List.map_inj_left.mp ?_ i (k i)⟩
  rw [← List.map_map,u,r]

omit [DecidableEq I] [Fintype I] in
theorem small_reverse (l : List I) (h : l.length ≤ 1) : l.reverse = l := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _::_::_ => simp at h

omit [DecidableEq I] [Fintype I] in
theorem reverse_silent (w : I → Bool) (a : ∀ l ∈ L, (l.filter w).length ≤ 1) :
    L.reverse.flatten.filter w = (L.flatten.filter w).reverse := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    simp only [List.reverse_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.filter_append,List.reverse_append,
      ih (fun u hu => a u (by simp [hu])),small_reverse _ (a l (by simp))]


omit [DecidableEq I] [Fintype I] in
theorem relabel_order (d : L.flatten.Nodup) (k : ∀ i, i ∈ L.flatten)
    (e : ∀ l ∈ L, l.map g = b) :
    ∃ σ : Equiv.Perm I, ∀ w, ¬ bad L w →
      (L.flatten.filter (w ∘ σ)).map g = ((L.flatten.filter w).map g).reverse := by
  obtain ⟨σ,u,t⟩ := reverse_perm d k e
  refine ⟨σ,fun w h => ?_⟩
  have z (l) (i : l ∈ L) : (l.filter w).length ≤ 1 :=
    le_of_not_gt fun c => h ⟨l,i,c⟩
  rw [← List.map_reverse,← reverse_silent w z,← u,List.filter_map,List.map_map,t]

theorem expectation (D : Probe I X) (f : I → ℝ) (φ : X → ℝ)
    {b : List (Letter X)} {q : ℝ} {k : ℕ}
    (a : ∀ i, (D.p i).mass true = q) (n : 0 ≤ q)
    (v : ∀ w, |(D.wired w).signed f φ| ≤ 2 * size w)
    (g : D.C.order.map (fun i => (D.C.edge i,D.weightedField f φ i)) = copies k b) :
    |(joint D.p).E (fun w => (D.wired w).signed f φ)| ≤
      2 * (k * ((b.length:ℝ)^2 * fee I q)) := by
  obtain ⟨W,t,z,u⟩ := copies.chunks _ _ g
  have nd : W.flatten.Nodup := u.symm ▸ D.C.nodup
  have l (r) (i : r ∈ W) : r.length = b.length := by rw [← z r i,List.length_map]
  obtain ⟨σ,j⟩ := relabel_order nd (fun i => by rw [u]; exact D.C.all _) z
  rw [← t]
  refine le_trans (biased a (L := W) σ _ v ?_)
    (mul_le_mul_of_nonneg_left (sweep_risk a nd n l) (by norm_num))
  intro w h
  rw [signed_total,signed_total,← reverse_charge,letters,letters,← u]
  exact congrArg _ (j w h)


end Rewind
end Gap

end PD3
