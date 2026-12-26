module

public import PD3.VectorLaw
public import PD3.VectorShuffle
public import PD3.BernConcentration

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace VectorOrder
open Gap Gap.Wind Marks Pulse Pin TraceArc MarkedCurrent PD3.Dyadic Real
set_option synthInstance.maxSize 512
variable {s H L ε : ℝ} {n r m : ℕ} {d : Fin 3} {ω : Ω} {σ : State n}
  {I : Type} [Fintype I] [DecidableEq I]

def allAxes (f : Finset I → (I → ℝ) → ℝ) : Test I :=
  fun S _ _ b => ∑ d, f S (fun i => b i d)

theorem allAxes_read (s : ℝ) (n r : ℕ) (f : Finset I → (I → ℝ) → ℝ) :
    xRead s n r (allAxes f) = fun ω => ∑ d, xComponent s n r d f ω := by
  funext ω
  exact Law.sum _ univ (fun d x => f (liveSet s n ω r x) (fun i => xVector s n ω x i d))

theorem allAxes_integral (hs : 0 < s) {f : Finset I → (I → ℝ) → ℝ}
    (a : Integrable (Marks.incoming s n r f) (law 3 s)) :
    Integrable (xRead s n r (allAxes f)) (law 3 s) ∧
    (∫ ω, xRead s n r (allAxes f) ω ∂law 3 s) =
      3 * ∫ ω, Marks.incoming s n r f ω ∂law 3 s := by
  have i (d : Fin 3) (_ : d ∈ univ) := (component_iso hs d n r f).integrable_snd a
  rw [allAxes_read]
  refine ⟨integrable_finsetSum _ i,?_⟩
  rw [integral_finsetSum _ i]
  simp only [← (component_iso hs _ n r f).integral_eq,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin]
  norm_num

def avg (s : ℝ) (n r : ℕ) (f : Test I) := ∫ ω, xRead s n r f ω ∂law 3 s

def vecPeak (I : Type) [Fintype I] := allAxes (I := I) (fun _ y => highEntry y)
def vecTotal (I : Type) := allAxes (I := I) (fun S y => T S y ^ 2)
def vecEnergy (I : Type) := allAxes (I := I) (fun S y => Z S y)
def diagLoss (I : Type) (K : ℝ) := allAxes (I := I) (fun S y => (Z S y - K)^2)

theorem peak_eq (hs : 0 < s) (n r m : ℕ) :
    avg s n r (vecPeak (Fin m)) = 3 * highMean s n r m :=
  (allAxes_integral hs (f := fun (_ : Finset (Fin m)) y => highEntry y)
    (high_int (Fin m) hs n r)).2

theorem total_eq (hs : 0 < s) (n r m : ℕ) :
    avg s n r (vecTotal (Fin m)) = 3 * markTotal s n r m :=
  (allAxes_integral hs (f := fun (S : Finset (Fin m)) y => T S y ^ 2)
    (totalAt_int (Fin m) hs n r)).2

theorem energy_eq (hs : 0 < s) (n r m : ℕ) :
    avg s n r (vecEnergy (Fin m)) = 3 * markSquare s n r m :=
  (allAxes_integral hs (f := fun (S : Finset (Fin m)) y => Z S y)
    (squareAt_int (Fin m) hs n r)).2

theorem diag_eq (hs : 0 < s) (n r m : ℕ) (K : ℝ) :
    avg s n r (diagLoss (Fin m) K) = 3 * empiricalLoss s n r m K :=
  (allAxes_integral hs (f := fun (S : Finset (Fin m)) y => (Z S y - K)^2)
    (empirical_identity hs n r m K).1).2

end VectorOrder

end PD3
