module

public import PD3.TwoWindows
public import PD3.MeanLoss
public import PD3.ScheduleGap

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Contact Gap
namespace Pulse

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (S : Schedule I X) (p : I → Law Bool) {x y : X} {G : Ground X} {d q : ℝ}
open Grid Gap Gap.Canopy Gap.Alarm Two

variable [Nonempty X] {N B J j j₀ R k g r : ℕ} (Z : Chart 3 N G)
  {s t low : ℝ} {P : Profile B}

def floorRate (X : Type) [Fintype X] (B j₀ R n : ℕ) (d : ℝ) :=
  minRate B j₀ R (B^n) (duration d) * vol X

def error (X : Type) [Fintype X] (B J j j₀ R n r g : ℕ) (s d low m t : ℝ) :=
  estimate X r g (floorRate X B j₀ R n d) m (Fine.budget X B J R (B^n) s (duration d) low m)
    (Fine.outage X J j g m t)

include Z in
theorem finite_exchange (b : RangeOK B N J) (room : Room P.a J k)
    (dt : P.a.δ = 1/t^104) (cost : Costs B P.n t s d) (rad : B^P.n ≤ N)
    (le : j ≤ J) (l₀ : j₀ ≤ J) (u : 16 ≤ B^P.n)
    (scale : width B (B^P.n) j ≤ R) (s₀ : 2*R+16 ≤ B^j₀) (side : 16*R ≤ N)
    (v₀ : 0 < low) (v₁ : low ≤ 1/2) (v₂ : 0 < r) (z : 2*g ≤ r)
    (den : 1 ≤ floorRate X B j₀ R P.n d)
    (edges : ∀ i, S.edge i ∈ G.edges)
    (L : List (List I)) (l : ∀ i ∈ L, G.Sweep S.edge i) (o : S.order = L.flatten)
    (h : ∀ i, (p i).mass true = q) (hq : 0 < q) (v : q ≤ 1/128)
    (qd : q ≤ duration d) (qp : q ≤ low) (hs : L.length*q ≤ s) (sl : s/2 ≤ L.length*q)
    (one : (S.circuit.deck p).OnePoint P.a (Sparse G B 2))
    (test : (I → Bool) → Prop) (x y : X) (ok : Supported S test x y r)
    (F : (I → Bool) → ℝ) (f : ∀ w, |F w| ≤ 1) (van : ∀ w, ¬test w → F w = 0)
    (alt : ∀ w k j i, k < r → j < r → test w → test (flip w i) →
      Flip (turn S w) (turn S (flip w i)) ((turn S w)^[k] x) ((turn S w)^[j] y) →
      F (flip w i) = -F w)
    (miss : (I → Bool) → Prop)
    (st : ∀ w, test w → ¬miss w → ∀ k j i, k < r → j < r →
      Flip (turn S w) (turn S (flip w i)) ((turn S w)^[k] x) ((turn S w)^[j] y) →
      test (flip w i)) :
    |(joint p).E F| ≤ (joint p).prob miss +
      error X B J j j₀ R P.n r g s d low (capacity P.a J) t := by
  obtain ⟨ht,hd,ds,st',pc,lc⟩ := cost
  obtain ⟨C,_,c⟩ := centered_chart Z (lt_of_lt_of_le (by omega) rad)
  obtain ⟨U,V,M,ord,lu,lv,du,dv,d'₀,d'₁⟩ := sweep_ends S ds hq qd L l o sl
  obtain ⟨vn,dis⟩ := split_nodup S ord
  have lu' : S.order = U.flatten ++ (M ++ V.flatten) := by rw [ord,List.append_assoc]
  let m := capacity P.a J
  let W := flow S p V.flatten
  let H := width B (B^P.n) j
  let good := fun y : SampleSpace I X =>
    Fine.regular C B J R H (B^P.n) g q m S (U.flatten ++ V.flatten) y.1 y.2
  have sz := C.enough b (by decide) room
  have cap := (mult_bounds P.a J).2.2.1
  have pos := P.a.N_pos.trans_le cap
  have hv : m ≤ vol X := by unfold m; linarith
  have cm T (a : Sparse G B 2 T) := C.count_bound b a (le_refl P.a.δ)
  have sz' (T) (sT : Sparse G B 2 T) : 2*Levels.count T.card P.a.δ ≤ vol X :=
    (mul_le_mul_of_nonneg_left (cm T sT) (by norm_num : (0:ℝ) ≤ 2)).trans sz
  have hp := obstacle_price S p P.a _ sz' (C.few b (by decide) (by decide) room) one cap hv
  have t' : m / vol X ≤ 1/2 := (div_le_div_iff₀ (vol_pos X) (by norm_num : (0:ℝ) < 2)).mpr
    (by unfold m; linarith)
  have n w := network S p w lv vn h hq.le d'₁
  have top : (rateLaw X p m).prob (fun y => ¬good y) ≤ Fine.outage X J j g m t := by
    apply Fine.failure C S p _ b (div_nonneg pos.le (vol_pos _).le) t' ht le scale edges pc _ _ g
    · intro x T hT
      have y := hp T hT (cm T hT) ∅ univ x
      rw [dt] at y
      exact y
    intro y
    have sw : ∀ i ∈ U++V, G.Sweep S.edge i :=
      fun i hi => (List.mem_append.mp hi).elim (lu i) (lv i)
    have y' := hot_price C S p h hq.le v L (U++V) l o
      ((mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 256)).trans st') sw d'₀ y
    rw [List.flatten_append] at y'
    exact y'.trans lc
  have expected := Fine.mean_loss (k := g) (R := R) (H := H) C S p L U l o lu lu'
    hs du b P.ample rad hq.le edges h v₀ v₁ qp (by linarith) pos.le V.flatten dis W
    (fixed S p V.flatten) n
  refine (unweight S p V.flatten test x y r (floorRate X B j₀ R P.n d)
    v₂ den ord n ok z pos.le F f van ?_ good ?_ _ _ expected top).trans ?_
  · intro w i j k hi hj hk tw tv a
    exact alt w i j k hi hj tw tv (post S _ w x y ord hk a)
  · rintro ⟨A,w⟩ ⟨w₁,w₂,w₃,w₄⟩
    refine ⟨w₄,w₃,?_⟩
    exact lower_total C b P.ample l₀ s₀ u c side w₂ subset_union_left w₁ (n w)
      (available S p U.flatten w lv vn h dv _ A) (duration_pos hd).le
  refine add_le_add (Law.prob_mono _ ?_) le_rfl
  rintro w ⟨tw,nw⟩
  exact of_not_not fun nm => nw ⟨tw,fun k j i hk hj hi a =>
    st w tw nm k j i hk hj (post S _ w x y ord hi a)⟩

end Pulse

end PD3
