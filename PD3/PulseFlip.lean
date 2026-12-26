module

public import PD3.PulseNetwork

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Contact Gap
namespace Pulse

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (S : Schedule I X) (p : I → Law Bool) (l : List I) (w : I → Bool)
  {x y a b : X} {i : I} {G : Ground X} {d q : ℝ}

omit [Fintype X] in
theorem agrees {v : I → Bool} (d : ∀ i ∈ l, v i = w i) (x : X) :
    l.foldl (fun z j => S.circuit.action v j z) x =
    l.foldl (fun z j => S.circuit.action w j z) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih (fun j hj => d _ (List.mem_cons_of_mem _ hj))]
    simp only [Circuit.action,d i (List.mem_cons_self ..)]

omit [Fintype X] in
theorem stationary {t : List I} (u : isolated S l w x y i) (n : i ∉ t)
    (s : ∀ j ∈ t, j ∈ l) (z : X) (a : z = x ∨ z = y) (j) (b : j ∈ t) :
    S.circuit.action w j z = z := by
  by_cases h : (S.circuit.edge j).Touch z
  · have d := u _ (s _ b) (by rintro rfl; contradiction)
      (a.elim (fun g => Or.inl (g ▸ h)) (fun g => Or.inr (g ▸ h)))
    simp [Circuit.action,d]
  exact congrArg Prod.snd (S.circuit.fixed w j z h)

omit [Fintype X] in
theorem slide {t : List I} (u : isolated S l w x y i) (n : i ∉ t)
    (s : ∀ j ∈ t, j ∈ l) (z : X) :
    t.foldl (fun z j => S.circuit.action w j z) (Equiv.swap x y z) =
    Equiv.swap x y (t.foldl (fun z j => S.circuit.action w j z) z) := by
  induction t generalizing z with
  | nil => rfl
  | cons j t ih =>
    have f := stationary S l w u n s x (Or.inl rfl) j (List.mem_cons_self ..)
    have g := stationary S l w u n s y (Or.inr rfl) j (List.mem_cons_self ..)
    have d : S.circuit.action w j (Equiv.swap x y z) =
        Equiv.swap x y (S.circuit.action w j z) := by
      by_cases a : z = x
      · simp [a,f,g]
      by_cases b : z = y
      · simp [b,f,g]
      rw [Equiv.swap_apply_of_ne_of_ne a b,Equiv.swap_apply_of_ne_of_ne
        (show S.circuit.action w j z ≠ x from fun e => a ((S.circuit.action w j).injective (e.trans f.symm)))
        (show S.circuit.action w j z ≠ y from fun e => b ((S.circuit.action w j).injective (e.trans g.symm)))]
    rw [List.foldl_cons,List.foldl_cons,d,ih (fun a => n (List.mem_cons_of_mem _ a))
      (fun _ a => s _ (List.mem_cons_of_mem _ a))]

omit [Fintype X] in
theorem effect (a : connects (S.edge i) x y) (z : X) :
    S.circuit.action (flip w i) i z = Equiv.swap x y (S.circuit.action w i z) := by
  have r : Equiv.swap (S.circuit.edge i).x (S.circuit.edge i).y = Equiv.swap x y := by
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact Equiv.swap_comm ..
  cases b : w i <;> simp [Circuit.action,flip,r,b]

theorem toggle {t : List I} (o : S.order = t ++ l) (k : i ∈ l)
    (a : usable S l w x y i) (z : X) :
    turn S (flip w i) z = Equiv.swap x y (turn S w z) := by
  obtain ⟨b,c,h⟩ := List.append_of_mem k
  have e : S.order = (t ++ b) ++ i :: c := by rw [o,h,List.append_assoc]
  have u := S.nodup
  rw [e,List.nodup_append,List.nodup_cons] at u
  have n : i ∉ t ++ b := fun v => u.2.2 i v i (List.mem_cons_self ..) rfl
  have m : i ∉ c := u.2.1.1
  have l' (j) (hj : j ∈ c) : j ∈ l := by simp [h,hj]
  change S.spatial (flip w i) z = Equiv.swap x y (S.spatial w z)
  rw [Schedule.spatial,Schedule.spatial,e]
  conv_lhs => rw [List.foldl_append,List.foldl_cons]
  conv_rhs => rw [List.foldl_append,List.foldl_cons]
  have g (v : List I) (b : i ∉ v) (j : I) (t : j ∈ v) : flip w i j = w j :=
    update_of_ne (by rintro rfl; contradiction) ..
  rw [agrees S _ w (g (t ++ b) n),agrees S _ w (g c m),effect S w a.1,
    slide S l w a.2 m l']

theorem realizes {t : List I} (o : S.order = t ++ l) (k : i ∈ l)
    (u : usable S l w (turn S w x) (turn S w y) i) :
    Flip (turn S w) (turn S (flip w i)) x y := by
  refine ⟨by rw [toggle S l w o k u,Equiv.swap_apply_left],
    by rw [toggle S l w o k u,Equiv.swap_apply_right],?_⟩
  intro z a b
  rw [toggle S l w o k u,Equiv.swap_apply_of_ne_of_ne
    ((turn S w).injective.ne a) ((turn S w).injective.ne b)]

end Pulse

end PD3
