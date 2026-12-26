module

public import PD3.RemovedFlags
public import PD3.ScheduleGap

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Wind
open Current Canopy Alarm

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  (S : Schedule I X) (p : I → Law Bool) {q low K s δ : ℝ}

open Probe Probe.Layout Real
variable {f : I → ℝ} {d t τ : ℕ} {l m : List I} (D : Probe I X)

variable {n : ℕ}

def offset (n i : ℕ) := n+i+3

theorem width_room (b : 100000 ≤ B) (n i : ℕ) :
    B^n ≤ width B (B^n) i ∧
    2*(2*width B (B^n) i)+B^n ≤ B^(offset n i) := by
  have u : 0 < B := by omega
  have v : B^n ≤ width B (B^n) i := (Nat.le_mul_of_pos_left _ (by
    unfold Canopy.factor; omega : 0 < Canopy.factor B)).trans (Nat.le_mul_of_pos_right _ (pow_pos u i))
  refine ⟨v,(show 2*(2*width B (B^n) i)+B^n ≤ 5*width B (B^n) i by omega).trans ?_⟩
  rw [offset,pow_add,pow_add,width,show 5*(Canopy.factor B*B^n*B^i) =
    (B^n*B^i)*(5*Canopy.factor B) by ring]
  apply Nat.mul_le_mul_left
  have k := Nat.mul_le_mul_left B b
  have z := Nat.mul_le_mul_left (B*B) b
  unfold Canopy.factor
  nlinarith only [b,k,z]

def pinLimit (a : Levels) (i d H : ℕ) :=
  (2*(d:ℝ)+2+2*capacity a i) + (H:ℝ)

theorem added_size (a : Levels) (i d : ℕ) (A U : Finset X)
    (x : X) (v : (U.card:ℝ) ≤ 2*capacity a i) :
    ((insert x (diagonal C d ∪ A ∪ U)).card:ℝ) ≤ pinLimit a i d A.card := by
  have z : ((insert x (diagonal C d ∪ A ∪ U)).card:ℝ) ≤
      ((2*(d:ℝ)+1)+A.card)+U.card+1 := by
    exact_mod_cast (card_insert_le ..).trans (Nat.add_le_add_right
      ((card_union_le ..).trans (Nat.add_le_add_right
       ((card_union_le ..).trans (Nat.add_le_add_right (diagonal_size C d) _)) _)) _)
  unfold pinLimit
  linarith only [v,z]

def tuned (B n i N J d t τ : ℕ) (s low : ℝ) :=
  let R := B^n
  let r := width B R i
  let j := offset n i
  let K := 32*s/low
  j ≤ J ∧ 16 ≤ R ∧ r ≤ d ∧ 4*d < N ∧ 0 < low ∧ low ≤ 1/2 ∧
    Moving.Top N t ∧ Tent.RangeEnd N τ ∧
    absorbs N d τ (wholePrice N B j R r t τ K low) (bandPrice B j R r t τ K low)

def tunedBill (V : ℝ) (B n i N d t τ : ℕ) (s δ low : ℝ) :=
  bill V N B (offset n i) (B^n) (width B (B^n) i) t τ d s δ low
    (2*depthCost B (B^n) N i 1)

end Wind
end Gap

end PD3
