module

public import PD3.ConductPositive
public import PD3.PinRemainder
public import PD3.WindingScatter

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Current MeshLift
namespace Gap.Conduct
open Gap Gap.Wind Marks Pin
set_option synthInstance.maxSize 512
variable {s K p Q : ℝ} {n d m M : ℕ}

theorem internal_void {X : Type} [Fintype X] [DecidableEq X] (π : Equiv.Perm X) (P : Finset X) :
    internal π P = (internal π ∅).filter (fun C => Disjoint C P) := by
  ext C
  rw [mem_filter,internal_iff,internal_iff,no_pins]
  constructor
  · rintro ⟨u,t⟩
    exact ⟨⟨subset_univ _,t⟩,Disjoint.mono_left u (dead_disjoint ..).symm⟩
  rintro ⟨⟨-,h⟩,v⟩
  refine ⟨fun x a => mem_dead.mpr ?_,h⟩
  rintro ⟨k,m⟩
  exact disjoint_left.mp v ((h.from_site a _).mpr ⟨k,mem_singleton_self _⟩) m

theorem average_void {X : Type} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    (f : X → ℝ) (hp : p ∈ Set.Icc 0 1) :
    ((chooseSet X p).E fun P => cycleSquares π P f) =
      ∑ C ∈ internal π ∅, (1-p)^C.card * (∑ x ∈ C, f x)^2 := by
  unfold cycleSquares
  conv_lhs => enter [2,P]; rw [internal_void π P,sum_filter]
  rw [Law.sum]
  refine sum_congr rfl fun C _ => ?_
  rw [← choose_void hp.1 hp.2 C,Law.prob,← Law.mul_const]
  exact Law.congr _ fun P => by simp [ind,ite_mul]

def voidEnergy (s p : ℝ) (n : ℕ) (ω : Ω) :=
  ∑ C ∈ loops s n ω, (1-p)^C.card * energy s n ω C

theorem void_exact (hp : p ∈ Set.Icc 0 1) (s : ℝ) (n : ℕ) (ω : Ω) :
    ((chooseSet (Point 3 n) p).E fun P => actualScatter s 0 P ω / V n) -
      Pin.cost s p n 0 ω = voidEnergy s p n ω := by
  let μ := chooseSet (Point 3 n) p
  change _ - μ.E (fun P => Pin.quad s n 0 ω (P.image Subtype.val)) = _
  simp only [μ,fixed_quad,actualScatter,scatter,add_div,Law.add,add_sub_cancel_right]
  simp only [div_eq_mul_inv,Law.mul_const]
  rw [average_void _ _ hp,voidEnergy,← physical_loops,sum_image
    (image_injective Subtype.val_injective).injOn,sum_mul]
  refine sum_congr rfl fun C _ => ?_
  rw [energy,D,Finset.sum_apply,Int.cast_sum,sum_image Subtype.val_injective.injOn,
    card_image_of_injective _ Subtype.val_injective,div_eq_mul_inv,mul_assoc]

theorem void_mean (hs : 0 < s) (hp : p ∈ Set.Icc 0 1) (n : ℕ) :
    Integrable (voidEnergy s p n) (law 3 s) ∧
    markedFlux s p n - Pin.mean s p n 0 = ∫ ω, voidEnergy s p n ω ∂law 3 s := by
  let μ := chooseSet (Point 3 n) p
  have h (P : Finset (Point 3 n)) (_ : P ∈ univ) :=
    ((scatter_limit hs 0 P).1.div_const (V n)).const_mul (μ.mass P)
  have g : voidEnergy s p n = fun ω =>
      (∑ P, μ.mass P * (actualScatter s 0 P ω / V n)) - Pin.cost s p n 0 ω :=
    funext fun ω => (void_exact hp s n ω).symm
  rw [g]
  refine ⟨(integrable_finsetSum _ h).sub (cost_int hs hp ..),?_⟩
  rw [integral_sub (integrable_finsetSum _ h) (cost_int hs hp ..),integral_finsetSum _ h]
  simp only [integral_const_mul,integral_div]
  rfl


theorem void_bound (hp : p ∈ Set.Ioc 0 1) (q : 0 < Q) (b : V n/Q < (M:ℝ)+1)
    (s : ℝ) (ω : Ω) :
    0 ≤ voidEnergy s p n ω ∧ voidEnergy s p n ω ≤
      shortEnergy s n M ω + (Q*(1/(p*V n)))*Phi s n ω := by
  have a := hp.1
  have y := sub_nonneg.mpr hp.2
  have v := V_pos n
  have w : 0 ≤ Q*(1/(p*V n)) := by positivity
  have c (C : Finset Loc) := energy_nonneg s n ω C
  unfold voidEnergy shortEnergy Phi
  refine ⟨sum_nonneg fun C _ => mul_nonneg (by positivity) (c C),?_⟩
  rw [sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun C _ => ?_
  split
  · exact le_add_of_le_of_nonneg (mul_le_of_le_one_left (c C)
      (pow_le_one₀ y (sub_le_self _ a.le))) (mul_nonneg w (c C))
  rename_i h
  rw [zero_add]
  refine mul_le_mul_of_nonneg_right ?_ (c C)
  have u : V n/Q ≤ C.card := b.le.trans (by exact_mod_cast Nat.lt_of_not_ge h)
  have m : 0 < p * (V n / Q) := by positivity
  apply le_of_mul_le_mul_right _ m
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u a.le)
    (by positivity)).trans ?_
  rw [← mul_assoc,mul_comm _ p]
  exact (last_budget ⟨a.le,hp.2⟩ C.card).1.trans_eq (by field_simp)

theorem void_cap (hs : 0 < s) (hp : p ∈ Set.Ioc 0 1) (q : 0 < Q)
    (b : V n/Q < (M:ℝ)+1) :
    markedFlux s p n - Pin.mean s p n 0 ≤
      (∫ ω, shortEnergy s n M ω ∂law 3 s) +
        (Q*(1/(p*V n))) * (∫ ω, Phi s n ω ∂law 3 s) := by
  obtain ⟨t,w⟩ := void_mean hs ⟨hp.1.le,hp.2⟩ n
  rw [w,← integral_const_mul,← integral_add (short_int hs ..) ((Phi_integrable hs n).const_mul _)]
  exact integral_mono t ((short_int hs ..).add ((Phi_integrable hs n).const_mul _))
    (fun ω => (void_bound hp q b s ω).2)


end Gap.Conduct

end PD3
