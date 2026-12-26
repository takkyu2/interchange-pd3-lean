module

public import PD3.BandDebit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

variable {w : List Bond3} {p : Equiv.Perm Loc} {P W : Finset (Point 3 n)}

theorem shift_inj (y : Point 3 n) :
    Injective (fun x : Point 3 n => (world n).proj (y.val+x.val)) := by
  obtain ⟨p,hp,e⟩ := local_roll y
  intro x z k
  apply Subtype.ext
  apply p.injective
  have t := congrArg Subtype.val k
  rw [← e,← e] at t
  simpa only [world,chart,canonical_project] using t

def slide (y : Point 3 n) : State n :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (shift_inj y))

theorem slide_left (x : Point 3 n) : Injective (fun y => slide y x) := by
  intro y z h
  apply shift_inj x
  change (world n).proj (y.val+x.val) = (world n).proj (z.val+x.val) at h
  simpa only [add_comm x.val] using h

theorem slide_point (y x : Point 3 n) :
    slide y x = (world n).proj (y.val+x.val) := rfl

theorem slide_apply {y : Point 3 n}
    (e : ∀ v : Loc, p ((world n).proj v).val = ((world n).proj (y.val+v)).val)
    (x : Point 3 n) :
    (slide y x).val = p x.val := by
  rw [slide_point]
  simpa only [world,chart,canonical_project] using (e x.val).symm

theorem restrict_execute (hw : ∀ e ∈ w, e ∈ bonds 3 n) (x : Point 3 n) :
    (restrictBox n (execute n w) x).val = execute n w x.val := by
  let f : Point 3 n → Point 3 n := fun z => ⟨execute n w z.val,execute_mem hw _ z.property⟩
  have j : Injective f := fun _ _ e => Subtype.ext (execute_inj n w (congrArg Subtype.val e))
  let σ : State n := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp j)
  rw [restriction (σ := σ) (f := execute n w) (fun _ => rfl)]
  rfl

theorem map_dead (σ σ' τ : State n) (e : Semiconj τ σ σ') (P : Finset (Point 3 n)) :
    dead σ' (P.image τ) = (dead σ P).image τ := by
  ext y
  obtain ⟨x,rfl⟩ := τ.surjective y
  simp only [mem_dead,Live,← e.eq,← (e.iterate_right _).eq,mem_image,τ.injective.eq_iff,exists_eq_right]

theorem slide_proj (y : Point 3 n) (u : Loc) :
    slide y ((world n).proj u) = (world n).proj (y.val+u) := by
  rw [slide_point]
  apply Grid.same.mpr
  intro i
  exact (Grid.residue n (u i)).add_left _

theorem slide_plus (y x : Point 3 n) (u : Loc) :
    slide y ((world n).proj (x.val+u)) = (world n).proj ((slide y x).val+u) := by
  rw [slide_proj,← add_assoc,slide_point]
  symm
  apply Grid.same.mpr
  intro i
  exact (Grid.residue n ((y.val+x.val) i)).add_right _


theorem slide_word {y : Point 3 n} (hp : Translation n p)
    (e : ∀ v : Loc, p ((world n).proj v).val = ((world n).proj (y.val+v)).val)
    (hw : ∀ j ∈ w, j ∈ bonds 3 n) (x : Point 3 n) :
    perWord d (P.image (slide y)) (w.map (bondMap p)) (slide y x) = perWord d P w x := by
  have a : ∀ j ∈ w.map (bondMap p), j ∈ bonds 3 n := by
    intro j hj
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
    exact (hp.mem_bonds u).mpr (hw u hu)
  have k : Semiconj (slide y) (restrictBox n (execute n w))
      (restrictBox n (execute n (w.map (bondMap p)))) := by
    intro z
    apply Subtype.ext
    rw [slide_apply e,restrict_execute hw,restrict_execute a,slide_apply e]
    exact hp.conjugates hw _
  unfold execute at k
  unfold perWord
  rw [map_dead _ _ _ k,sum_image (slide y).injective.injOn]
  simp only [slide_apply e,relabel_visits d hp hw]

theorem slide_band {y : Point 3 n} (hp : Translation n p)
    (e : ∀ v : Loc, p ((world n).proj v).val = ((world n).proj (y.val+v)).val)
    (hw : ∀ j ∈ w, j ∈ bonds 3 n) (q : 16*T ≤ side n) (P : Finset (Point 3 n)) :
    Tent.band (tor n) (perWord d (P.image (slide y)) (w.map (bondMap p))) T =
      Tent.band (tor n) (perWord d P w) T := by
  change (∑ x, smear T _ x ^ 2) = ∑ x, smear T _ x ^ 2
  rw [← Equiv.sum_comp (slide y)]
  simp only [cube_rep _ _ q,← slide_plus,slide_word d hp e hw]

theorem slide_mean (hs : 0 < s) (q : 16*T ≤ side n)
    (W : Finset (Point 3 n)) (y : Point 3 n) (ρ : ℝ) :
    average d (W.image (slide y)) s ρ T = average d W s ρ T := by
  obtain ⟨p,hp,e⟩ := local_roll y
  have z : (chooseSet (Point 3 n) ρ).image (Finset.image (slide y)) =
      chooseSet (Point 3 n) ρ := by
    exact marks_image (fun _ : Point 3 n => Law.coin ρ) (fun _ : Point 3 n => Law.coin ρ)
      (slide y) (slide y).injective (fun _ => rfl)
      (fun x h => False.elim (h ((slide y).surjective x)))
  unfold average
  conv_lhs => rw [← z,Law.image_E]
  refine Law.congr _ fun P => ?_
  rw [← image_union]
  have h := Axis.remap_law hs n (bondMap p) (bondMap p).injective
    (fun j hj => (hp.mem_bonds j).mpr hj)
    (fun w => Tent.band (tor n) (perWord d ((W ∪ P).image (slide y)) w) T)
    (fun w => Tent.band (tor n) (perWord d (W ∪ P) w) T)
    (fun _ hw => slide_band d hp e hw q (W ∪ P))
  simpa only [perWord_history,total] using h.integral_eq


end CurrentBand
end Gap

end PD3
