module

public import PD3.PinWeight
public import PD3.Stationary

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin

def timeSq (s : ℝ) (n k : ℕ) (x : Loc) (ω : Ω) := (S s n ω x k 0 : ℝ)^2

def siteTerm (s : ℝ) (n t j : ℕ) (x : Loc) (ω : Ω) :=
  if Long (box s n ω) x t then timeSq s n j x ω else 0

def life (s : ℝ) (n : ℕ) (x : Loc) (ω : Ω) :=
  (orbitIn (sites 3 n) (box s n ω) x).card

theorem duration (s : ℝ) (n : ℕ) (ω : Ω) {x : Loc} (hx : x ∈ sites 3 n) (t : ℕ) :
    Long (box s n ω) x t ↔ t < life s n x ω :=
  long_iff (box_inj ..) (box_mem s n ω) hx _

/-- A sum over actual first pin-to-pin displacements. t = 0 retains all cycles. -/
def quad (s : ℝ) (n t : ℕ) (ω : Ω) (B : Finset Loc) :=
  (∑ x ∈ sites 3 n, ∑ j ∈ range (volumeN n),
    ind (arc (box s n ω) x j B) * siteTerm s n t (j+1) x ω) / V n

def cost (s p : ℝ) (n t : ℕ) (ω : Ω) :=
  random (sites 3 n) p (quad s n t ω)

def rootCorr (s p : ℝ) (n t : ℕ) (x : Loc) (ω : Ω) :=
  p*(1-p)^life s n x ω * siteTerm s n t (life s n x ω) x ω

def corr (s p : ℝ) (n t : ℕ) (ω : Ω) :=
  ∑ C ∈ (loops s n ω).filter (fun C => t < C.card),
    p*(1-p)^C.card*C.card * energy s n ω C

variable {s p : ℝ}

theorem weight_expansion (s p : ℝ) (n t j : ℕ) (ω : Ω) {x : Loc} (hx : x ∈ sites 3 n) :
    weight p (life s n x ω) j * siteTerm s n t (j+1) x ω =
      p^2*(1-p)^j * siteTerm s n (max t j) (j+1) x ω +
        if life s n x ω = j+1 then rootCorr s p n t x ω else 0 := by
  simp only [weight,rootCorr,siteTerm,duration s n ω hx,max_lt_iff]
  split_ifs <;> first | omega | (simp_all only [and_self]; ring)

theorem single_root (s : ℝ) (hp : p ∈ Set.Icc 0 1) (n t : ℕ) (ω : Ω)
    {x : Loc} (hx : x ∈ sites 3 n) :
    random (sites 3 n) p (fun B => ∑ j ∈ range (volumeN n),
        ind (arc (box s n ω) x j B) * siteTerm s n t (j+1) x ω) =
      (∑ j ∈ range (volumeN n), p^2*(1-p)^j * siteTerm s n (max t j) (j+1) x ω)
        + rootCorr s p n t x ω := by
  have a (j : ℕ) : random (sites 3 n) p (fun B =>
        ind (arc (box s n ω) x j B) * siteTerm s n t (j+1) x ω) =
      weight p (life s n x ω) j * siteTerm s n t (j+1) x ω := by
    rw [life,← arc_prob hp (box_inj ..) (box_mem s n ω) hx j]
    exact Law.mul_const (chooseSet (↥(sites 3 n)) p)
      (fun B => ind (arc (box s n ω) x j (B.image Subtype.val))) _
  rw [random_sum _ _ _ (fun j B => ind (arc (box s n ω) x j B) * siteTerm s n t (j+1) x ω)]
  simp only [a,weight_expansion s p n t _ ω hx,sum_add_distrib]
  congr 1
  have lo : 0 < life s n x ω := card_pos.mpr ⟨_,self_mem _ hx⟩
  have hi : life s n x ω ≤ volumeN n :=
    (card_le_card (filter_subset ..)).trans_eq (size_eq _)
  rw [sum_eq_single (life s n x ω - 1)]
  · rw [ite_eq_left (by omega)]
  · intro j _ e; exact ite_eq_right (by omega)
  · simp only [mem_range]; omega

theorem root_sum (s p : ℝ) (n t : ℕ) (ω : Ω) :
    (∑ x ∈ sites 3 n, rootCorr s p n t x ω) / V n = corr s p n t ω := by
  rw [← regroup (box_inj ..) (box_mem s n ω),sum_div,corr,sum_filter]
  refine sum_congr rfl fun C hc => ?_
  have a (x) (hx : x ∈ C) :
      rootCorr s p n t x ω =
      if t < C.card then p*(1-p)^C.card * (D s n ω C 0 : ℝ)^2 else 0 := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hc
    rw [← orbit_fiber (box_inj ..) (box_mem s n ω) y] at hx
    obtain ⟨b,e⟩ := mem_filter.mp hx
    rw [rootCorr,siteTerm,duration s n ω b,timeSq]
    unfold life
    rw [endpoint_lift s n ω b,e]
    split <;> simp
  rw [sum_congr rfl a,sum_const,nsmul_eq_mul]
  unfold energy
  split <;> ring

/-- Conditional on the entire clock word. The endpoint collision adds
one positive correction term for every cycle longer than the cutoff. -/
theorem finite_identity (s : ℝ) (hp : p ∈ Set.Icc 0 1) (n t : ℕ) (ω : Ω) :
    cost s p n t ω =
      (∑ j ∈ range (volumeN n), p^2*(1-p)^j *
        ((∑ x ∈ sites 3 n, siteTerm s n (max t j) (j+1) x ω) / V n)) + corr s p n t ω := by
  have a (A : Finset Loc) (f : Finset Loc → ℝ) :
      random A p (fun B => f B / V n) = random A p f / V n := by
    simp only [random,div_eq_mul_inv,Law.mul_const]
  unfold cost quad
  rw [a,random_sum _ _ _ (fun x B => ∑ j ∈ range (volumeN n),
    ind (arc (box s n ω) x j B) * siteTerm s n t (j+1) x ω),
    sum_congr rfl (fun x hx => single_root s hp n t ω hx),
    sum_add_distrib,add_div,root_sum,sum_comm,sum_div]
  simp only [← mul_sum,mul_div_assoc]

end Pin

end PD3
