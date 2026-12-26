module

public import PD3.MatchEffect

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Canopy
def Adherent (A : Setup) (l : List (Indices 3 n s m)) (x : Root n s m) :=
  Pool.usable A l x.1 → ∀ i : Indices 3 n s m,
    (i,x.2) ∉ (sample A x.1).unmarked →
    (∃ t, visitFree (world n) A.B (Gap.level A.B n) (A.B^A.r)
      (canopy (sample A x.1) (tor n) l (32*s/A.p) (chance s m) (A.B^A.r) x.1.2.1)
      ((sample A x.1).truePerm^[t] (i,x.2))) ∧
    ∀ α : Fin 3,
    |electric A α x.1 (i,x.2) - anchor A l α x| ≤ distance A l α x

def reachAt (A : Setup) (l : List (Indices 3 n s m)) (x : Root n s m) :=
  (route A l x.1).2 x.2

def buffer (A : Setup) (K : ℕ) := 2*width A.B (A.B^A.r) K + 1

def emptyAt (M : ℕ) (x : Root n s m) :=
  ∀ z, Close M 0 z → place x z ∉ x.1.1

theorem empty_hit (w : Pool.usable A l x.1) (h : emptyAt M x)
    {y : Harmonic.Vertex n s m} (a : (tor n).dist x.2 y.2 ≤ M) :
    y ∉ (sample A x.1).P := by
  unfold Probe.P Gap.pins Pool.sample
  rw [Harmonic.sites_base (Harmonic.many_pins w.1)]
  have g := h _ ((Panel.offset_bound _ _).mono a)
  rw [Panel.place_offset] at g
  exact fun f => g ((in_face ..).mp f).2

theorem adherent_of (a : Ready A l)
    (g₀ : Pool.usable A l x.1 → emptyAt (buffer A (reachAt A l x)) x) :
    Adherent A l x := by
  intro w i v
  let T := sample A x.1
  let z := (i,x.2)
  have edges (j) : T.C.edge j ∈ (tor n).edges :=
    mem_image.mpr ⟨j.2.1,mem_univ _,rfl⟩
  have y := (chosen a w).2 x.2
  obtain ⟨g,u,m₀,b,n₀,f,c,hs,hp,hf,hq,_⟩ := a
  have free : ∃ t, visitFree (world n) A.B (Gap.level A.B n) (A.B^A.r)
      (canopy T (tor n) l (32*s/A.p) (chance s m) (A.B^A.r) x.1.2.1) (T.truePerm^[t] z) := by
    by_contra! h
    obtain ⟨j,t⟩ : Live T.truePerm T.P z := of_not_not (mt (mem_dead ..).mpr v)
    rw [← iterate_succ_apply] at t
    exact empty_hit w (g₀ w)
      (before_exit (world n) T edges y.2.1 (z := z) (j+1) (fun k _ => h k) _ le_rfl) t
  refine ⟨free,fun α => ?_⟩
  have r := approach (world n) T g u (k := reachAt A l x+1+A.r)
    (by unfold reachAt; have := y.1; omega) b rfl hq edges (z := z) y.2.1 v
    ((tor n).self x.2 |>.le.trans (Nat.zero_le 1)) free (electric A α x.1)
  rw [Pool.anchor,ite_eq_left w,distance,ite_eq_left w]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [sq_abs,radius_sq]
  exact r

open Wind
variable {β : ℝ}

def localTax (A : Setup) (l : List (Indices 3 n s m)) (a : ℝ) (x : Root n s m) :=
  tax (world n) A.B (testLevel n) (A.B^A.r) (fog A.r A.B A.p l x.1) x.2 a

theorem localTax_mean (u : Funded A β ρ l) {a : ℝ} (p : 0 ≤ a) :
    (rooted (lot n s ρ A.p m)).E (localTax A l a) ≤ allowance a := by
  rw [Panel.root_mean,div_le_iff₀ (V_pos n),mul_comm]
  exact u.2.2.2.2.1 a p

theorem reach_le (u : Ready A l) (v : Pool.usable A l x.1) {a : ℝ} (p : 1 ≤ a) :
    a ^ reachAt A l x ≤ localTax A l a x := by
  have d := ((chosen u v).2 x.2).2.2 a p
  rw [Harmonic.canopy_base (Harmonic.many_pins v.1)] at d
  exact d

def short (A : Setup) (l : List (Indices 3 n s m)) (K : ℕ) (x : Root n s m) :=
  Pool.usable A l x.1 → reachAt A l x ≤ K

theorem short_prob (u : Funded A β ρ l) (K : ℕ) :
    (rooted (lot n s ρ A.p m)).prob (fun x => ¬short A l K x) ≤ allowance 2 / 2^K := by
  rw [le_div_iff₀ (by positivity),Law.prob,← Law.mul_const]
  refine (Law.mono _ fun y => ?_).trans (localTax_mean u (by norm_num))
  by_cases q : short A l K y
  · rw [ind_false (not_not.mpr q),zero_mul]
    exact zero_le_one.trans (tax_one _ (by norm_num))
  rw [ind_true q,one_mul]
  obtain ⟨w,v⟩ := not_imp.mp q
  exact (pow_le_pow_right₀ (by norm_num) (le_of_not_ge v)).trans (reach_le u.1 w (by norm_num))

theorem buffer_mono (a : Ready A l) (d : K ≤ M) : buffer A K ≤ buffer A M := by
  have g := a.1.base
  unfold buffer width
  gcongr

theorem adherent_bound (u : Funded A β ρ l) (h : ρ ∈ Set.Ioc (0:ℝ) 1) (K : ℕ) :
    (rooted (lot n s ρ A.p m)).prob (fun x => ¬Adherent A l x) ≤
      allowance 2 / 2^K + count (buffer A K) * ρ := by
  refine (Law.prob_mono _ fun x y => ?_).trans
    (and_bound _ (short_prob u K) (neighbors_bound _ (buffer A K)
      (fun x => x.2 ∉ x.1.1) (pin_chance A.p h).le))
  exact fun w => y (adherent_of u.1 fun v z c => w.2 z (c.mono (buffer_mono u.1 (w.1 v))))

theorem adherent_small (A : Setup) {ε : ℝ} (p : 0 < ε) (e : ℕ) :
    ∀ᶠ n in atTop, ∀ ρ, ρ ∈ Set.Ioc (0:ℝ) 1 → ρ^e*sideR n ≤ 1 →
      ∀ {m : ℕ} {l : List (Indices 3 n s m)} {β}, Funded A β ρ l →
      (rooted (lot n s ρ A.p m)).prob (fun x => ¬Adherent A l x) ≤ ε := by
  have b : 0 < ε/2 := by positivity
  obtain ⟨K,t⟩ := pow_unbounded_of_one_lt (allowance 2 / (ε/2)) (by norm_num : (1:ℝ) < 2)
  have j := count_pos (buffer A K)
  filter_upwards [density_small e (div_pos b j)] with n g
  intro ρ h y m l β a
  have w := (le_div_iff₀ j).mp (g ρ y)
  have r : allowance 2 / 2^K ≤ ε/2 :=
    (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ b).mp t).le)
  exact (adherent_bound a h K).trans (by linarith only [w,r])

end Gap.Sync

end PD3
