module

public import PD3.Simultaneous

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Grid Toth34.Route
open Contact Parts Real
namespace Gap
namespace Fine

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J j k r R H : ℕ} (C : Chart 3 N G) {t q m : ℝ}

variable {s d low : ℝ} {tail : List I}

theorem crude {W : X → X → ℝ} (h : Network W) (π : Equiv.Perm X) (P : Finset X) :
    loss W π P ≤ 8 * vol X ^ 2 := by
  have b (U : Finset X) : (U.card:ℝ) ≤ vol X := Nat.cast_le.mpr (card_le_univ _)
  have u (a) : (∑ i ∈ P, |err W π P a i|) ≤ vol X * 8 := by
    unfold err
    refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..).trans ?_
    rw [sum_parts π P (fun x => |netRow W π P a x|)]
    have t := sum_le_card_nsmul (space π P) (fun x => |netRow W π P a x|) 8
      (fun _ _ => h.bound ..)
    rw [nsmul_eq_mul] at t
    exact t.trans (mul_le_mul_of_nonneg_right (b _) (by norm_num))
  refine ((sum_le_sum (s := P) (fun a _ => u a))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (b P) (by unfold vol; positivity :
    0 ≤ vol X * 8)).trans_eq (by ring)

omit [DecidableEq X] in
theorem edges_card (G : Ground X) : (G.edges.card:ℝ) ≤ 8*vol X := by
  have y := Probe.sum_ends G (fun _ => 1) (fun _ => zero_le_one)
  simp only [sum_const,nsmul_eq_mul,card_univ,mul_one] at y
  unfold vol
  linarith [Nat.cast_nonneg (α := ℝ) G.edges.card]

def sampling (X : Type) [Fintype X] (s d low : ℝ) :=
  8*vol X * exp (-(d/low)/2) + vol X * exp (-(32*s/low)/2)

def budget (X : Type) [Fintype X] (B J R r : ℕ) (s d low m : ℝ) :=
  Probe.lossCost X B J R r (32*s/low) low (4*m) + sampling X s d low * (8*vol X^2)

theorem mean_loss (S : Schedule I X) (p : I → Law Bool)
    (L U : List (List I)) (l : ∀ i ∈ L, G.Sweep S.edge i)
    (o : S.order = L.flatten) (w : ∀ i ∈ U, G.Sweep S.edge i)
    (o' : S.order = U.flatten ++ tail)
    (hs : L.length*q ≤ s) (hd : d ≤ U.length*q)
    (g : RangeOK B N J) (amp : Ample B) (rn : r ≤ N)
    (q₀ : 0 ≤ q) (edges : ∀ i, S.edge i ∈ G.edges)
    (f : ∀ i, (p i).mass true = q) (a : 0 < low) (b : low ≤ 1/2) (c : q ≤ low)
    (u : 0 ≤ s) (j : 0 ≤ m) (v : List I) (z : ∀ i ∈ U.flatten, i ∉ v.toFinset)
    (W : (I → Bool) → X → X → ℝ) (fixed : Probe.FixedBy v.toFinset W)
    (nw : ∀ w, Network (W w)) :
    (rateLaw X p m).E (fun y =>
      ind (regular C B J R H r k q m S (U.flatten ++ v) y.1 y.2) *
        loss (W y.2) (turn S y.2) y.1) ≤ budget X B J R r s d low m := by
  let K := 32*s/low
  let E := Probe.lossCost X B J R r K low (4*m)
  let D := 8*vol X^2
  let ok := regular C B J R H r k q m S (U.flatten ++ v)
  let good := Flags.Complete S G U.flatten K
  have en : 0 ≤ E := by unfold E Probe.lossCost; positivity
  have dn : 0 ≤ D := by unfold D vol; positivity
  have nr : U.flatten.Nodup := (List.nodup_append.mp (o' ▸ S.nodup : (U.flatten ++ tail).Nodup)).1
  have flag : (Flags.marks I q low).prob (fun h => ¬good h) ≤ sampling X s d low := by
    refine (Flags.regular S q₀ a c L U l o w nr hs hd).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (edges_card G) (exp_pos _).le) le_rfl
  rw [rateLaw,Law.pair_E]
  refine le_trans ?_ (le_of_eq (Law.const (chooseSet X (m/vol X)) (budget X B J R r s d low m)))
  apply Law.mono
  intro P
  let cost w := ind (ok P w) * loss (W w) (turn S w) P
  rw [← Flags.combine q₀ c a (show low ≤ 1 by linarith) p f cost]
  have cap (h) : (joint (Flags.rates low h)).E cost ≤ E + ind (¬good h)*D := by
    by_cases good' : good h
    · rw [ind_false (not_not.mpr good'),zero_mul,add_zero]
      by_cases t : (P.card:ℝ) ≤ 4*m
      · refine Probe.loss_bound (v := v) (H := H) v.toFinset C S P a b good' (by unfold K; positivity)
          o' z g amp rn q₀ edges t fixed nw (ok P) ?_
        intro y hy x hx
        apply (access ..).mpr
        rw [insert_eq_of_mem hx]
        exact hy.1 x hx
      refine le_trans ?_ en
      have fc : cost = fun _ => 0 := funext fun y => by
        unfold cost
        rw [ind_false (show ¬ok P y from fun d => t d.2.2.1),zero_mul]
      rw [fc,Law.const]
    rw [ind_true good',one_mul]
    refine le_add_of_nonneg_of_le en ?_
    refine le_trans ?_ (le_of_eq (Law.const (joint (Flags.rates low h)) D))
    apply Law.mono
    intro y
    exact (mul_le_of_le_one_left (loss_nn ..) (ind_mem _).2).trans (crude (nw y) _ _)
  refine ((Flags.marks I q low).mono cap).trans ?_
  rw [Law.add,Law.const,Law.mul_const]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right flag dn)

end Fine
end Gap

end PD3
