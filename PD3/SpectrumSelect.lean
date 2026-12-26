module

public import PD3.SpectrumUnmask

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  {l : List I} {h : I → Bool} {f : I → ℝ}
  {q : ℝ} {s δ : ℝ}
open Probe Probe.Layout

variable (C : Chart 3 N G) (D : Probe I X) {n : ℕ} {tail : List I}
variable (b : ∀ i, |f i| ≤ 1) (m : 0 ≤ M) (d e : ℕ)
  (L W : List (List I)) (c : ∀ i ∈ L, G.Sweep D.C.edge i)
  (o : D.C.order = L.flatten) (y : ∀ i ∈ W, G.Sweep D.C.edge i)
  (order : D.C.order = W.flatten ++ tail)
  (u : L.length*q ≤ s) (v : δ ≤ W.length*q)
  (hq : 0 ≤ q) (p₀ : 0 < low) (p₁ : low ≤ 1/2) (z : q ≤ low)
  (rates : ∀ i, (D.p i).mass true = q)

def highBill (V : ℝ) (n N B j R r t τ d e : ℕ) (s δ low M H : ℝ) :=
  let K := 32*s/low
  let A := price N B j R r t τ e K low
  2*master e*(legRate s M τ e * V) +
    (primary n d τ e V K M A + damage n d τ e V K M A * H) +
    discard e V s δ low

include b m c o y order u v hq p₀ p₁ z rates

theorem average_pins (a : proper N B J j R r q) (sect : D.Sectioned G N f)
    (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
    (ed : ∀ i, D.C.edge i ∈ G.edges) (v₀ : q ≤ 1/128)
    (m₁ : Fits M N d) (space : 4 * lengthNeeded e d < N) (r₀ : r ≤ d)
    (line : Gap.diagonal C (lengthNeeded e d) ⊆ insert D.x D.A)
    (x : weight (Fintype.card X) τ e (price N B j R r t τ e (32*s/low) low) ≤ M)
    (ν : Law (Finset X)) {H : ℝ}
    (risk : ∀ U ⊆ full D, budget ν (extend D U) C B J R r e q (32*s/low) low W.flatten ≤ H) :
    ν.E (fun Z => moment (addPins D Z) f e) ≤
    highBill (vol X) (Fintype.card X) N B j R r t τ d e s δ low M H := by
  have sp : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg _) hq).trans u
  have k := marked_bound C D a sect top endp order ed (by positivity) p₀ p₁ m₁
    space r₀ line x z rates ν risk
  have w := main_price C D b m d e L c o u hq p₀ p₁ z rates v₀ endp (32*s/low) W.flatten
  exact (unmask_mean D b m d e L W c o y order u v hq p₀ p₁ z rates τ ν).trans
    (add_le_add (k.trans (add_le_add (mul_le_mul_of_nonneg_left w
      (mul_nonneg (by norm_num) (zero_le_one.trans (master_one e)))) le_rfl)) le_rfl)

end Spectrum
end Gap

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  {l : List I} {h : I → Bool} {f : I → ℝ}
  {q : ℝ} {s δ : ℝ}
open Probe Probe.Layout

variable (C : Chart 3 N G) (D : Probe I X) {n : ℕ} {tail : List I}
open Canopy Alarm Wind
variable {k i : ℕ} {u : ℝ}

def highRisk (V : ℝ) (B R N i e : ℕ) (u K low : ℝ) :=
  (1+K*V/low) * depthCost B R N i 1 + depthCost B R N i ((u^104)^(2*e))

variable [Nonempty X]

theorem high_hazard (l : List I) (e : ℕ) (v : 0 ≤ K) (p : 0 < low)
    (g : RangeOK B N J) (a : Levels) (room : Room a J k)
    (h : 2 ≤ u) (hj : i ≤ J) (dt : a.δ = 1/u^104)
    (ed : ∀ z, D.C.edge z ∈ G.edges)
    (one : (D.C₀.deck D.p).OnePoint a (Sparse G B 2))
    (pc : priceFactor B * ((B^r:ℕ):ℝ)^3 * ((1/u)^90)^6 ≤ 1/2)
    (hot' : ∀ y, (joint D.p).prob (fun w => y ∈ hot G (B^r) q D.C l w) ≤
      ((1/u)^1000)^(6*2^(r+1))) :
    budget (chooseSet X (capacity a i/vol X)) D C B J (B^r) (width B (B^r) i)
      e q K low l ≤ highRisk (vol X) B (B^r) N i e u K low := by
  have z := cloud_depth C D.C D.p l D.A D.x g a room h hj dt ed one pc hot'
  have w := simultaneous_depth C D.C D.p D.A D.x l (b := e) g a room h hj dt ed one pc hot'
  rw [Law.prob,rateLaw,Law.pair_E] at z w
  unfold budget hazard highRisk
  rw [Law.add,Law.const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left z (by unfold vol; positivity)) w

end Spectrum
end Gap

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  {l : List I} {h : I → Bool} {f : I → ℝ}
  {q : ℝ} {s δ : ℝ}
open Probe Probe.Layout

variable (C : Chart 3 N G) (D : Probe I X) {n : ℕ} {tail : List I}
open Canopy Alarm Wind
variable {k i : ℕ} {u : ℝ}

def adjust (n B m i N J d t τ e : ℕ) (s low M : ℝ) :=
  let R := B^m
  let r := width B R i
  let j := Wind.offset m i
  let K := 32*s/low
  j ≤ J ∧ 16 ≤ R ∧ r ≤ d ∧ 4*lengthNeeded e d < N ∧ 0 < low ∧ low ≤ 1/2 ∧
    Moving.Top N t ∧ Tent.RangeEnd N τ ∧ Fits M N d ∧
    weight n τ e (price N B j R r t τ e K low) ≤ M

def totalBill (n : ℕ) (V : ℝ) (B m i N d t τ e : ℕ) (s δ low M u : ℝ) :=
  highBill V n N B (Wind.offset m i) (B^m) (width B (B^m) i) t τ d e s δ low M
    (highRisk V B (B^m) N i e u (32*s/low) low)

omit [DecidableEq X] in
theorem select_two (a : Levels) (i : ℕ) {h : ℝ} (ν : Law (Finset X)) (f : Finset X → ℝ)
    (h₀ : ∀ U, 0 ≤ f U) (u : ν.E (fun U => (U.card:ℝ)) ≤ capacity a i) (v : ν.E f ≤ h) :
    ∃ Z : Finset X, (Z.card:ℝ) ≤ 2*capacity a i ∧ f Z ≤ 2*(1+h) := by
  have z := a.N_pos.trans_le (mult_bounds a i).2.2.1
  have w := (ν.nonneg_E h₀).trans v
  exact two_bounds ν (fun _ => Nat.cast_nonneg _) h₀ z (by positivity) u
    (v.trans (le_add_of_nonneg_left zero_le_one))

end Spectrum
end Gap

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  {l : List I} {h : I → Bool} {f : I → ℝ}
  {q : ℝ} {s δ : ℝ}
open Probe Probe.Layout

variable (C : Chart 3 N G) (D : Probe I X) {n : ℕ} {tail : List I}
open Canopy Alarm Wind
variable {k i : ℕ} {u : ℝ}
variable [Nonempty X] (S : Schedule I X) (p : I → Law Bool)

include C in
theorem select_high
    (g : RangeOK B N J) (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/u^104) (cost : Costs B P.n u s δ)
    (w : adjust (Fintype.card X) B P.n i N J d t τ e s low M)
    (edges : ∀ i, S.edge i ∈ G.edges)
    (L : List (List I)) (l : ∀ i ∈ L, G.Sweep S.edge i) (o : S.order = L.flatten)
    (rates : ∀ i, (p i).mass true = q) (hq : 0 < q) (v : q ≤ 1/128) (qd : q ≤ δ)
    (ql : q ≤ low) (hs : L.length*q ≤ s) (sl : s/2 ≤ L.length*q)
    (one : (S.circuit.deck p).OnePoint P.a (Sparse G B 2))
    (sect : ∀ D : Probe I X, D.C = S → D.Sectioned G N f)
    (A : Finset X) :
    ∃ U : Finset X, A ⊆ U ∧ (U.card:ℝ) ≤ pinLimit P.a i (lengthNeeded e d) A.card ∧
      (joint p).E (fun z => measured S.circuit.wiring (face S.circuit.first U)
        (GateCharge.spatial S.circuit f) z ^ (e+1)) ≤
      2*(1+totalBill (Fintype.card X) (vol X) B P.n i N d t τ e s δ low M u) := by
  obtain ⟨ht,hd,ds,st,pc,lc⟩ := cost
  obtain ⟨level,b,c,z,hp,hb,tp,ep,fits,ab⟩ := w
  obtain ⟨W,y,⟨m,hm⟩,wl,wu⟩ := partial_sweeps S L l o hq qd (by linarith)
  have ht' (x : X) := (hot_price C S p rates hq.le v L W l o
    ((mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 256)).trans st) y wu x).trans lc
  let x := Classical.arbitrary X
  let T := Gap.diagonal C (lengthNeeded e d) ∪ A
  let F := Probe.mk S p T univ x (fun _ => false)
  let ν := chooseSet X (capacity P.a i/vol X)
  have line : Gap.diagonal C (lengthNeeded e d) ⊆ insert F.x F.A :=
    fun _ g => mem_insert_of_mem (mem_union_left _ g)
  have r := width_room g.base P.n i
  have a : proper N B J (Wind.offset P.n i) (B^P.n) (width B (B^P.n) i) q :=
    ⟨g,P.ample,level,b,r.1,r.2,hq.le⟩
  have ij : i ≤ J := by unfold Wind.offset at level; omega
  have sp : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg _) hq.le).trans hs
  have budget₀ (U : Finset (I × X)) (_ : U ⊆ full F) :=
    high_hazard C (extend F U) W.flatten e (show 0 ≤ 32*s/low by positivity) hp g P.a room
      ht ij dt edges one pc ht'
  have k₁ := average_pins C F (sect F rfl).1 fits.positive.le d e L W l o y hm hs wl hq.le
    hp hb ql rates a (sect F rfl) tp ep edges v fits z c line ab ν budget₀
  have m₀ := P.a.N_pos.trans_le (mult_bounds P.a i).2.2.1
  have n : capacity P.a i ≤ vol X := by linarith only [m₀,capacity_half C g room ij]
  obtain ⟨Y,sz,ok⟩ := select_two P.a i ν (fun Z => moment (addPins F Z) f e)
    (fun _ => moment_pos ..) (mark_mean m₀.le n).le k₁
  exact ⟨insert x (T ∪ Y),fun _ h => mem_insert_of_mem (mem_union_left _ (mem_union_right _ h)),
    added_size C P.a i _ A Y x sz,ok⟩

end Spectrum
end Gap

end PD3
