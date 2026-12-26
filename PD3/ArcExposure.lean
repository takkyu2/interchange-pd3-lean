module

public import PD3.ReadArc
public import PD3.CellLaw

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool)

def keys (c : Wiring S G) (P Q : Finset S) (x : S) (w : G → Bool) :=
  exposed c (dead (c.perm w) P ∪ inputs (c.perm w) Q x)

def observeArc (c : Wiring S G) (P Q : Finset S) (x : S) (w : G → Bool) :=
  (dead (c.perm w) P, inputs (c.perm w) Q x, blend (keys c P Q x w) w (fun _ => false))

def residual (c : Wiring S G) (P Q : Finset S) (x : S) (w : G → Bool) :=
  freeze c (keys c P Q x w) w

variable {c p} {P Q : Finset S} {x : S} {w v : G → Bool}

theorem read_fiber (c : Wiring S G) (P : Finset S) (a : x ∈ Q) (w : G → Bool) :
    Fiber c (observeArc c P Q x) w (keys c P Q x w) (P ∪ dead (c.perm w) P) := by
  intro v
  simp only [observeArc,Prod.mk.injEq]
  constructor
  · rintro ⟨e,r,f⟩
    have k : keys c P Q x v = keys c P Q x w := by rw [keys,keys,e,r]
    rw [k] at f
    refine ⟨fun i hi => ?_,?_⟩
    · simpa [blend,hi] using congrFun f i
    rw [← e,all_iff (published_all ..)]
  rintro ⟨hw,l⟩
  have t (z) (hz : z ∈ dead (c.perm w) P ∪ inputs (c.perm w) Q x) :
      c.perm w z = c.perm v z :=
    output_eq c z w v fun i hi => (hw i ((exposed_iff ..).mpr ⟨z,hz,hi⟩)).symm
  have d : Published (c.perm v) P (dead (c.perm w) P) :=
    ⟨(closed_eq (fun z hz => t z (mem_union_left _ hz))).mp (closed_dead _ _),dead_disjoint ..⟩
  have e := ((all_iff d).mp l).symm
  have r := (inputs_eq (pin_live (c.perm w) a)
    (fun z hz => t z (mem_union_right _ hz))).2.2
  have k : keys c P Q x v = keys c P Q x w := by rw [keys,keys,e,r]
  exact ⟨e,r,k.symm ▸ blend_of_agree hw (fun _ => false)⟩

theorem seen_tip (f : observeArc c P Q x v = observeArc c P Q x w) (a : x ∈ Q) :
    tip (c.perm v) Q x = tip (c.perm w) Q x := by
  have b := (((read_fiber c P a w) v).mp f).1
  exact (inputs_eq (pin_live (c.perm w) a) (τ := c.perm v) (fun z hz =>
    output_eq c z w v fun i hi =>
      (b i ((exposed_iff ..).mpr ⟨z,mem_union_right _ hz,hi⟩)).symm)).2.1

theorem residual_grounded (a : x ∈ Q) (b : 0 < (joint p).mass w) (P : Finset S)
    (c : Wiring S G) : Grounded (residual c P Q x w) p (P ∪ dead (c.perm w) P) :=
  (read_fiber c P a w).grounded b

def resumeProb (c : Wiring S G) (p : G → Law Bool) (P Q : Finset S)
    (x y : S) (w : G → Bool) :=
  hit (residual c P Q x w) p (P ∪ dead (c.perm w) P) y (tip (c.perm w) Q x)

/-- Read the arc from a pin x until it first reaches Q ⊇ P. At the tip,
the original exit probability is given exactly by the Dirichlet solution. -/
theorem resume_exact (c : Wiring S G) (e : P ⊆ Q) (a : x ∈ P) (b : 0 < (joint p).mass w)
    (y : S) :
    (joint p).cond (observeArc c P Q x) w (fun v => ind (Route.exit (c.perm v) P x = some y)) =
      resumeProb c p P Q x y w := by
  refine Eq.trans ?_ ((read_fiber c P (e a) w).arrival b y (tip (c.perm w) Q x))
  apply Law.cond_congr
  intro v hv
  have r := congrArg Prod.fst hv
  change dead (c.perm v) P = dead (c.perm w) P at r
  rw [read_exit e a,seen_tip hv (e a),r]

/-- Only the observable strictly before resuming the search may multiply
the exit indicator here. The success event itself is not conditioned on. -/
theorem resume_payoff (c : Wiring S G) (p : G → Law Bool) (e : P ⊆ Q) (a : x ∈ P)
    (y : S) (F : (G → Bool) → ℝ)
    (s : ∀ v w, observeArc c P Q x v = observeArc c P Q x w → F v = F w) :
    (joint p).E (fun w => F w * ind (Route.exit (c.perm w) P x = some y)) =
      (joint p).E (fun w => F w * resumeProb c p P Q x y w) := by
  rw [← (joint p).total (observeArc c P Q x)]
  apply Law.congr_on
  intro w hw
  rw [← resume_exact c e a hw,← Law.cond_mul]
  apply Law.cond_congr
  intro v hv
  rw [s v w hv]

end Current

end PD3
