module

public import PD3.OuterCover

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Canopy

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j k r R : ℕ} (C : Chart 3 N G)


def checkSize (B : ℕ) := 5^3 * (20000*B+7)^3

def rawFactor (B : ℕ) :=
  ((7*factor B)^3 * (33^18 + checkSize B)) * B^3 * (branching B)^2

include C in
omit [DecidableEq X] in
theorem ball_price (b : 0 < B) (r : 0 < R) (j : ℕ) (a : X) :
    (ball G a (3*width B R j)).card ≤ (7*factor B)^3 * R^3 * (B^3)^j := by
  refine (C.ball_card a _).trans ?_
  have p := width_pos b r j
  calc
    _ ≤ (7*width B R j)^3 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by unfold width; ring

theorem check_price (r : 0 < R) (j : ℕ) (x : X) :
    (inspect C B R j x).card ≤ checkSize B * R^3 := by
  rw [checkSize,mul_assoc]
  refine (card_biUnion_le_card_mul _ _ ((20000*B+7)^3*R^3) ?_).trans
    (Nat.mul_le_mul_right _ (lifts_bound C x))
  intro z _
  rw [cube_card,← mul_pow]
  apply Nat.pow_le_pow_left
  nlinarith [Nat.le_mul_of_pos_right B r]

theorem part_pos (B : ℕ) : 0 < (7*factor B)^3 * (33^18 + checkSize B) := by
  unfold factor
  positivity

theorem raw_price (b : 0 < B) (r : 0 < R) (j : ℕ) (a : X) :
    (raw C B R j a).card ≤ (rawFactor B * R^3)^(2^j) := by
  rw [raw]
  split
  next e =>
    subst j
    apply (card_biUnion_le_card_mul _ _ (33^18) ?_).trans
    · simp only [pow_zero,pow_one]
      have v := ball_price C b r 0 a
      rw [pow_zero,mul_one] at v
      refine (Nat.mul_le_mul v (Nat.le_add_right _ (checkSize B))).trans ?_
      have t := Nat.le_mul_of_pos_right ((7*factor B)^3 * (33^18 + checkSize B))
        (pow_pos b 3)
      have n : 0 < branching B := by unfold branching; positivity
      have l := t.trans (Nat.le_mul_of_pos_right _ (pow_pos n 2))
      refine le_trans ?_ (Nat.mul_le_mul_right (R^3) l)
      exact le_of_eq (by ring)
    intro y _
    rw [card_powersetCard]
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (C.ball_card _ _) _)
  next e =>
    let W := (branching B ^ 2) ^ (2^j)
    have v (x : X) : ((inspect C B R j x).biUnion (C.witnesses B j)).card ≤
        (checkSize B * R^3) * W :=
      (card_biUnion_le_card_mul _ _ W (fun u _ => C.count_le B (by decide) j u)).trans
        (Nat.mul_le_mul_right _ (check_price C r j x))
    have c := (card_biUnion_le_card_mul (ball G a (2*width B R j))
      (fun x => (inspect C B R j x).biUnion (C.witnesses B j)) _ (fun x _ => v x))
    have w : (ball G a (2*width B R j)).card ≤ _ :=
      (card_le_card (show ball G a (2*width B R j) ⊆ ball G a (3*width B R j) from
        fun _ h => mem_ball.mpr ((mem_ball.mp h).trans (by omega)))).trans (ball_price C b r j a)
    let A := (7*factor B)^3 * (33^18 + checkSize B)
    have t : (7*factor B)^3 * checkSize B ≤ A^ (2^j) :=
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans
        (Nat.le_pow (by positivity : 0 < (2:ℕ)^j))
    have y : j < 2^j := Nat.lt_two_pow_self
    have z : 2 ≤ 2^j := by omega
    refine (c.trans (Nat.mul_le_mul_right _ w)).trans ?_
    calc
      _ = ((7*factor B)^3*checkSize B)*(B^3)^j*W*(R^3)^2 := by ring
      _ ≤ A^(2^j)*(B^3)^(2^j)*W*(R^3)^(2^j) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul t
          (Nat.pow_le_pow_right (pow_pos b 3) y.le))) (Nat.pow_le_pow_right (pow_pos r 3) z)
      _ = _ := by simp only [W,A,rawFactor,mul_pow]

def priceFactor (B : ℕ) := (netSize B ^ 2 + 1) * rawFactor B

theorem catalog_count (b : 0 < B) (r : 0 < R) (j : ℕ) (a : X) :
    (netSize B ^ 2 + 1) * (catalog C B R j a).card ≤ (priceFactor B * R^3)^(2^j) := by
  let M := netSize B
  let A := rawFactor B * R^3
  let D := M^2+1
  let Q := D*A
  rw [priceFactor,Nat.mul_assoc _ (rawFactor B) (R^3)]
  change D * _ ≤ Q ^ (2^j)
  induction j generalizing a with
  | zero =>
    rw [catalog,pow_zero,pow_one]
    apply Nat.mul_le_mul_left
    exact (card_filter_le ..).trans (by simpa using raw_price C b r 0 a)
  | succ j ih =>
    let n := 2^j
    let S := (neighbors C B R j a).biUnion (catalog C B R j)
    have p : 0 < D := by unfold D; positivity
    have f : D*S.card ≤ M*Q^n := by
      have v : S.card ≤ (neighbors C B R j a).card * (Q^n / D) :=
        card_biUnion_le_card_mul _ _ _ fun x _ =>
          (Nat.le_div_iff_mul_le p).mpr ((Nat.mul_comm _ D).trans_le (ih x))
      apply (Nat.mul_le_mul_left _ (v.trans (Nat.mul_le_mul_right _
        (neighbor_count C B R j a)))).trans
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    have u : D*A^n ≤ Q^n := by
      rw [show Q = D*A from rfl,mul_pow D A n]
      exact Nat.mul_le_mul_right _ (Nat.le_pow (show 0 < n by unfold n; positivity))
    have d : (merge S).card ≤ S.card^2 := card_image_le.trans_eq
      (by rw [card_product,pow_two])
    rw [catalog]
    apply (Nat.mul_le_mul_left _ ((card_filter_le ..).trans ((card_union_le ..).trans
      (Nat.add_le_add (raw_price C b r (j+1) a) d)))).trans
    rw [pow_succ 2 j,pow_mul,pow_mul]
    apply le_of_mul_le_mul_left _ p
    change D*(D*((A^n)^2+S.card^2)) ≤ D*(Q^n)^2
    calc
      _ = (D*A^n)^2 + (D*S.card)^2 := by ring
      _ ≤ (Q^n)^2 + (M*Q^n)^2 := Nat.add_le_add (Nat.pow_le_pow_left u 2)
        (Nat.pow_le_pow_left f 2)
      _ = _ := by unfold D; ring

end Canopy
end Gap

end PD3
