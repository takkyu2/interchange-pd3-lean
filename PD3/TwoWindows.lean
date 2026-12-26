module

public import PD3.Unweight

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Contact Gap
namespace Pulse

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (S : Schedule I X) (p : I → Law Bool) (l : List I) (w : I → Bool)
  {x y a b : X} {i : I} {G : Ground X} {d q : ℝ}

def duration (d : ℝ) := min (d/2) (1/2)

theorem duration_pos (d₀ : 0 < d) : 0 < duration d := lt_min (by positivity) (by positivity)

theorem split_length {s : ℝ} (sp : 4*d ≤ s) (a : 0 < q) (b : q ≤ duration d)
    {m : ℕ} (v : s/2 ≤ m*q) :
    ∃ n : ℕ, 2*n ≤ m ∧ duration d ≤ n*q ∧ n*q ≤ d ∧ n*q ≤ 1 := by
  let n := ⌈duration d / q⌉₊
  have g : duration d ≤ n*q := (div_le_iff₀ a).mp (Nat.le_ceil _)
  have t := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg (a.le.trans b) a.le)).le a.le
  rw [add_mul,one_mul,div_mul_cancel₀ _ a.ne'] at t
  have y := min_le_left (d/2) (1/2)
  have u := min_le_right (d/2) (1/2)
  change (n:ℝ)*q ≤ duration d + q at t
  change duration d ≤ _ at y u
  have z : (2*(n:ℝ)) * q ≤ m*q := by linarith
  exact ⟨n,by exact_mod_cast le_of_mul_le_mul_right z a,g,by linarith,by linarith⟩

theorem ends {Y : Type} (L : List Y) (n : ℕ) (v : 2*n ≤ L.length) :
    ∃ A M B, L = A ++ M ++ B ∧ A.length = n ∧ B.length = n := by
  let K := L.drop n
  have d : n ≤ K.length := by unfold K; rw [List.length_drop]; omega
  refine ⟨L.take n,K.take (K.length-n),K.drop (K.length-n),?_,?_,?_⟩
  · rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  · rw [List.length_take,min_eq_left (by omega)]
  rw [List.length_drop]; omega

omit [DecidableEq I] [DecidableEq X] [Fintype I] [Fintype X] in
theorem sweep_ends {s : ℝ} (sp : 4*d ≤ s) (a : 0 < q) (b : q ≤ duration d)
    (L : List (List I)) (t : ∀ l ∈ L, G.Sweep S.edge l) (o : S.order = L.flatten)
    (v : s/2 ≤ L.length*q) :
    ∃ U V : List (List I), ∃ M : List I,
      S.order = U.flatten ++ M ++ V.flatten ∧
      (∀ l ∈ U, G.Sweep S.edge l) ∧ (∀ l ∈ V, G.Sweep S.edge l) ∧
      duration d ≤ U.length*q ∧ duration d ≤ V.length*q ∧
      (U++V).length*q ≤ 2*d ∧ V.length*q ≤ 1 := by
  obtain ⟨n,f,g,c,j⟩ := split_length sp a b v
  obtain ⟨U,M,V,rfl,u,w⟩ := ends L n f
  refine ⟨U,V,M.flatten,by simpa only [List.flatten_append] using o,
    fun i h => t i (by simp [h]),fun i h => t i (by simp [h]),by rwa [u],by rwa [w],?_,by rwa [w]⟩
  rw [List.length_append,u,w,Nat.cast_add]
  linarith

omit [Fintype I] [DecidableEq X] [Fintype X] in
theorem split_nodup {U V M : List I} (o : S.order = U ++ M ++ V) :
    V.Nodup ∧ ∀ i ∈ U, i ∉ V.toFinset := by
  have y := S.nodup
  rw [o,List.nodup_append] at y
  exact ⟨y.2.1,fun i hi h => y.2.2 i (List.mem_append_left _ hi) i (List.mem_toFinset.mp h) rfl⟩

end Pulse

end PD3
