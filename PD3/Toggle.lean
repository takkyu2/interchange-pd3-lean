module

public import PD3.SpliceCharge

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Route Current
namespace Splice

variable {S : Type} [DecidableEq S] [Fintype S]
  {π τ : Equiv.Perm S} {P : Finset S} {a b x y : S} {i j k r : ℕ}

open Two

theorem no_pin (ha : a ∈ P) : r ≤ lag π P a ↔ ∀ i < r, π^[i+1] a ∉ P := by
  constructor
  · exact fun h i hi => before_lag (hi.trans_le h)
  intro v
  by_contra! h
  exact v _ h (pin_live π ha).mem

theorem ready_iff (π : Equiv.Perm S) (m : ℕ) (a b : S) :
    Ready π m a b ↔ a ≠ b ∧ m ≤ lag π {a,b} a ∧ m ≤ lag π {a,b} b := by
  have ha : a ∈ ({a,b} : Finset S) := by simp
  have hb : b ∈ ({a,b} : Finset S) := by simp
  rw [no_pin ha,no_pin hb]
  constructor
  · rintro h
    refine ⟨apart h,fun i hi e => ?_,fun i hi e => ?_⟩
    · exact (Or.elim (mem_insert.mp e) (h.1 i hi)
        fun z => h.2.2.1 ⟨i+1,hi,mem_singleton.mp z⟩)
    exact (Or.elim (mem_insert.mp e) (fun z => h.2.2.2 ⟨i+1,hi,z⟩)
      fun z => h.2.1 i hi (mem_singleton.mp z))
  rintro ⟨n,x,y⟩
  refine ⟨fun i hi e => x i hi (e.symm ▸ ha),fun i hi e => y i hi (e.symm ▸ hb),?_,?_⟩
  · rintro ⟨_|i,hi,e⟩
    · exact n e
    exact x i hi (e.symm ▸ hb)
  rintro ⟨_|i,hi,e⟩
  · exact n.symm e
  exact y i hi (e.symm ▸ ha)

theorem next_iff (n : a ≠ b) : Same π a b ↔ Current.tip π {a,b} a = b := by
  have ha : a ∈ ({a,b} : Finset S) := by simp
  have hb : b ∈ ({a,b} : Finset S) := by simp
  constructor
  · rintro ⟨k,e⟩
    rcases mem_insert.mp (tip_pin (pin_live π ha)) with h|h
    · have u : IsPeriodicPt π (lag π {a,b} a+1) a := h
      have q : b ∈ inputs π {a,b} a := mem_image.mpr
        ⟨k%(lag π {a,b} a+1),mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _)),
          (u.iterate_mod_apply k).trans e⟩
      exact (n.symm (input_root q hb)).elim
    exact mem_singleton.mp h
  exact fun e => ⟨lag π {a,b} a+1,e⟩

theorem toggles (c : Cut π τ {a,b} a b i j) :
    Same τ a b ↔ ¬Same π a b := by
  rw [next_iff c.ne,next_iff c.ne,c.swaps]
  constructor
  · intro u v
    exact c.ne (tip_inj c.ha c.hb (v.trans u.symm))
  intro n
  have h := (mem_insert.mp (tip_pin (pin_live π c.ha))).resolve_right
    (fun k => n (mem_singleton.mp k))
  exact mem_singleton.mp ((mem_insert.mp (tip_pin (pin_live π c.hb))).resolve_left
    (fun w => c.ne (tip_inj c.ha c.hb (h.trans w.symm))))

theorem charge_neg (c : Cut π τ {a,b} a b i j)
    (h : Ready π r a b) (k : Ready τ r a b) : charge τ r a b = -charge π r a b := by
  rw [charge,charge,ind_true h,ind_true k,toggles c]
  by_cases y : Same π a b <;> norm_num [y]

theorem eligible (h : Ready π (2*r) a b)
    (u : i < r) (v : j < r) (f : Flip π τ (π^[i] a) (π^[j] b)) :
    Cut π τ {a,b} a b i j ∧ Ready π r a b ∧ Ready τ r a b := by
  obtain ⟨d,x,y⟩ := (ready_iff π (2*r) a b).mp h
  have c : Cut π τ {a,b} a b i j := ⟨by simp,by simp,d,by omega,by omega,f⟩
  rw [ready_iff,ready_iff]
  have p := c.length_eq
  have q := c.comm.length_eq
  exact ⟨c,⟨d,by omega,by omega⟩,d,by omega,by omega⟩

end Splice

end PD3
