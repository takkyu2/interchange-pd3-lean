module

public import PD3.BandEmbed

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

variable {e u : Bond3} {w : List Bond3} {x y : Loc} {M R : ℕ}

variable {ω : Ω} {h : n ≤ m}

def origin (n : ℕ) : Point 3 n := ⟨0,center_mem n⟩

theorem cube_rep (F : Point 3 n → ℝ) (x : Point 3 n) (u : 16*T ≤ side n) :
    smear T F x =
    Tent.coef T * ∑ r ∈ range T, ∑ v ∈ Moving.box r, F ((world n).proj (x.val+v)) := by
  have e : smear T F x = Tent.coef T * ∑ y, Tent.peak (tor n) T x y * F y := by
    rw [mul_sum,smear]
    refine sum_congr rfl fun y _ => ?_
    rw [Tent.weight,mul_comm (F y),mul_assoc]
  rw [e,Tent.peak_total]
  refine congrArg (Tent.coef T * ·) (sum_congr rfl ?_)
  intro r h
  have m := mem_range.mp h
  have b := Tent.ball_sum (world n) ((world n).root x) F
    (show 2*r < side n by unfold side at *; omega)
  rw [(world n).repr] at b
  exact b

theorem cube_radius {r : ℕ} {v : Loc} (p : v ∈ Moving.box r) : PD3.radius v ≤ r := by
  apply Finset.sup_le
  intro i _
  have h := abs_le.mp (in_cube.mp p i)
  simp only [Pi.zero_apply] at h
  omega

theorem proj_val (h : 2*PD3.radius x ≤ n) : ((world n).proj x).val = x := by
  have z := central h
  let v : Point 3 n := ⟨x,sites_mem.mpr fun i => ⟨(z i).1.le,(z i).2.le⟩⟩
  exact congrArg (fun y : Point 3 n => y.val) ((world n).repr v)

def centerValue (s : ℝ) (n M T : ℕ) (ω : Ω) :=
  smear T (clippedField d s n M ω) (origin n)

theorem center_agree (h : n ≤ m) (q : boundedLegs s n R ω)
    (u : 16*T ≤ side n) (z : 2*(T+2*R+M*R) ≤ n) :
    centerValue d s m M T ω = centerValue d s n M T ω := by
  have v : 16*T ≤ side m := by unfold side at *; omega
  unfold centerValue
  rw [cube_rep _ _ v,cube_rep _ _ u]
  refine congrArg (Tent.coef T * ·) (sum_congr rfl fun r hr => sum_congr rfl fun x hx => ?_)
  have i := mem_range.mp hr
  have e := cube_radius hx
  have a : ((world n).proj x).val = x := proj_val (by omega)
  have b : (world m).proj x = includeSite h ((world n).proj x) :=
    Subtype.ext ((proj_val (by omega : 2*PD3.radius x ≤ m)).trans a.symm)
  simp only [origin,zero_add,b]
  exact compare_clip d h q z _ (by rw [a]; omega)


theorem coordinate_roll {z : ℤ} (h : lo n ≤ z ∧ z ≤ hi n) :
    ∃ r : Equiv.Perm ℤ,
      (∀ t, (lo n ≤ r t ∧ r t ≤ hi n) ↔ lo n ≤ t ∧ t ≤ hi n) ∧
      (∀ t, (lo n ≤ t ∧ t ≤ hi n) → r (nextCoord n t) = nextCoord n (r t)) ∧
      (∀ t, (lo n ≤ t ∧ t ≤ hi n) → r t ≡ z+t [ZMOD (n:ℤ)+3]) := by
  let a := if z < 0 then z+(n+3) else z
  have ha : 0 ≤ a ∧ a ≤ n+3 := by unfold a; unfold hi lo at h; split <;> omega
  refine ⟨rotation n a ha,fun _ => turn_mem ha,fun _ => turn_next ha,?_⟩
  intro t ht
  change Torus.turn n a t ≡ z+t [ZMOD (n:ℤ)+3]
  rw [Torus.turn,ite_eq_left ht,Int.modEq_iff_dvd]
  unfold a
  split_ifs <;> first | exact ⟨0,by omega⟩ | exact ⟨1,by omega⟩ | exact ⟨-1,by omega⟩

theorem local_roll (y : Point 3 n) :
    ∃ p : Equiv.Perm Loc, Translation n p ∧
      ∀ v : Loc, p ((world n).proj v).val = ((world n).proj (y.val+v)).val := by
  choose r a b c using fun i => coordinate_roll (sites_mem.mp y.property i)
  let p := Equiv.piCongrRight r
  have h : Translation n p := by
    constructor
    · intro e
      rw [bonds_mem,bonds_mem,sites_mem,sites_mem]
      exact forall_congr' fun i => a i _
    intro e he
    funext i
    change r i (endpoint n e i) = endpoint n (p e.1,e.2) i
    by_cases u : i = e.2
    · simp only [endpoint,u,↓reduceIte]
      exact b _ _ (sites_mem.mp (bonds_mem.mp he) _)
    simp [endpoint,u,p]
  refine ⟨p,h,?_⟩
  intro v
  let x := (world n).proj v
  let w : Point 3 n := ⟨p x.val,sites_mem.mpr fun i => (a i _).mpr (sites_mem.mp x.property i)⟩
  have g : Grid.project n w.val = Grid.project n (y.val+v) := by
    apply Grid.same.mpr
    intro i
    exact (c i _ (sites_mem.mp x.property i)).trans ((Grid.residue n (v i)).add_left _)
  rw [canonical_project] at g
  exact congrArg (fun z : Point 3 n => z.val) g



def baseFlow (n M : ℕ) (w : List Bond3) (y : Loc) :=
  ∑ x ∈ sites 3 n, ind (¬Long (execute n w) x M) * visits n d y w x

theorem baseFlow_history (s : ℝ) (n M : ℕ) (ω : Ω) (y : Point 3 n) :
    baseFlow d n M (history s n ω) y.val = clippedField d s n M ω y := by
  rw [clippedField,selected_as_sum,baseFlow,← sum_attach]
  change (∑ x : Point 3 n,
    ind (¬Long (execute n (history s n ω)) x.val M) * visits n d y.val (history s n ω) x.val) = _
  refine sum_congr rfl fun x _ => ?_
  rw [clip_short,execute,← box_word]
  simp only [Long,Ne,← iterate_physical,Subtype.val_inj]

theorem relabel_visits {p : Equiv.Perm Loc} (hp : Translation n p)
    (hw : ∀ e ∈ w, e ∈ bonds 3 n) (x y : Loc) :
    visits n d (p y) (w.map (bondMap p)) (p x) = visits n d y w x := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    have he := hw e (List.mem_cons_self ..)
    have h : PD3.jump n (bondMap p e) (p x) = PD3.jump n e x := by
      rw [PD3.jump,PD3.jump,← hp.endpt e he]
      change (if p x = p e.1 then step e.2 else 0) -
        (if p x = p (endpoint n e) then step e.2 else 0) = _
      simp only [p.injective.eq_iff]
    have a := hp.conjugates (w := [e]) (by simpa using he) x
    change p (Equiv.swap e.1 (endpoint n e) x) =
        Equiv.swap (bondMap p e).1 (endpoint n (bondMap p e)) (p x) at a
    rw [List.map_cons,visits,visits,h,← a,
      ih (fun _ a => hw _ (List.mem_cons_of_mem e a)),
      show (bondMap p e).1 = p e.1 from rfl,p.injective.eq_iff]


end CurrentBand
end Gap

end PD3
