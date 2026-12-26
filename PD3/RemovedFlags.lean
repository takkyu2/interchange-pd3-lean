module

public import PD3.ThinnedBudget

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

def flagLoss (V s δ low : ℝ) :=
  12 * ((8*V * exp (-(δ/low)/2) + V * exp (-(32*s/low)/2)) *
    (2*((32*s/low)*V + V))^2 + 16*exp (-V))

omit [DecidableEq X] in
theorem estimate_loss
    (L W : List (List I)) (a : ∀ i ∈ L, G.Sweep S.edge i)
    (o : S.order = L.flatten) (b : ∀ i ∈ W, G.Sweep S.edge i)
    (e : S.order = W.flatten ++ m) (u : L.length*q ≤ s) (v : δ ≤ W.length*q)
    (hq : 0 ≤ q) (p₀ : 0 < low) (z : q ≤ low) :
    12 * (Flags.marks I q low).E (fun h =>
      ind (¬Flags.Complete S G W.flatten (32*s/low) h) * (Flags.count univ h:ℝ)^2) ≤
        flagLoss (vol X) s δ low := by
  let M := (32*s/low)*vol X + vol X
  have h : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg _) hq).trans u
  have hn : W.flatten.Nodup := (List.nodup_append.mp (e ▸ S.nodup :
    (W.flatten ++ m).Nodup)).1
  have f : 2*((Fintype.card I:ℝ)*(q/low)) ≤ M-vol X := by
    unfold M
    rw [add_sub_cancel_right]
    exact flag_mean S L a o hq p₀ u (Fine.edges_card G)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 12)
  refine (flag_tail _ hq p₀ z (by unfold M vol; positivity) f).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((Flags.regular S hq p₀ z L W a o b hn u v).trans
      (add_le_add (mul_le_mul_of_nonneg_right (Fine.edges_card G) (exp_pos _).le) le_rfl))
    (sq_nonneg _)) le_rfl

def bill (V : ℝ) (N B j R r t τ d : ℕ) (s δ low risk : ℝ) :=
  let K := 32*s/low
  let A := wholePrice N B j R r t τ K low
  let H := bandPrice B j R r t τ K low
  volumeFactor r d τ K A H * V + errorFactor V τ K low A * risk + flagLoss V s δ low

theorem remove_flags
    (a : proper N B J j R r q) (b : D.Sectioned G N f)
    (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
    (line : D.PinSpan G N r d)
    (L W : List (List I)) (c : ∀ i ∈ L, G.Sweep D.C.edge i)
    (o : D.C.order = L.flatten) (y : ∀ i ∈ W, G.Sweep D.C.edge i)
    (order : D.C.order = W.flatten ++ m) (edges : ∀ i, D.C.edge i ∈ G.edges)
    (u : L.length*q ≤ s) (v : δ ≤ W.length*q)
    (hq : 0 ≤ q) (p₀ : 0 < low) (p₁ : low ≤ 1/2) (z : q ≤ low)
    (rates : ∀ i, (D.p i).mass true = q)
    (e : absorbs N d τ (wholePrice N B j R r t τ (32*s/low) low)
      (bandPrice B j R r t τ (32*s/low) low))
    {risk : ℝ} (hr : (joint D.p).prob (fun w =>
      ¬ D.openCloud C B J R r q W.flatten w) ≤ risk) :
    (joint D.p).E (D.power f) ≤ bill (vol X) N B j R r t τ d s δ low risk := by
  have h : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg _) hq).trans u
  have pk : 0 ≤ 32*s/low := by positivity
  have t₀ := prices_nonneg N B j R r t τ (32*s/low) low
  have ef := (factors_nonneg (vol X) r d τ (by unfold vol; positivity) t₀.1 t₀.2 pk p₀).2
  have law := Flags.combine hq z p₀ (by linarith : low ≤ 1) D.p rates
  rw [← law (D.power f)]
  refine ((Flags.marks I q low).mono
    (under_flags C D a b top endp line order edges pk p₀ p₁ e)).trans ?_
  rw [Law.add,Law.add,Law.const,Law.const_mul,Law.const_mul]
  unfold Law.prob
  rw [law]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr ef))
    (estimate_loss D.C L W c o y order u v hq p₀ z)

end Wind
end Gap

end PD3
