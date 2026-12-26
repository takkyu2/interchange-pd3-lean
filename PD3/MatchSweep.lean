module

public import PD3.PoolProfile

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

abbrev Tick (s : ℝ) (m : ℕ) := LayerIndex s × Fin (m+1)

def ticks (s : ℝ) (m : ℕ) : List (Tick s m) := layers s ×ˢ bins m

def key (a : Tick s m) (e : Link 3 n) : Indices 3 n s m := (a.1,e,a.2)

def tick (i : Indices 3 n s m) : Tick s m := (i.1,i.2.2)

def row (n : ℕ) (a : Tick s m) :=
  (sweep (bonds 3 n)).map (key a)

def rows (n : ℕ) (s : ℝ) (m : ℕ) := (ticks s m).map (row n)

theorem ticks_mem (a : Tick s m) : a ∈ ticks s m := by
  exact List.mem_product.mpr ⟨layers_mem _ _,by simp [bins]⟩

theorem ticks_length (s : ℝ) (m : ℕ) : (ticks s m).length = slots s m := by
  rw [ticks,List.length_product]
  simp [layers,bins,slots]

theorem rows_order (n : ℕ) (s : ℝ) (m : ℕ) :
    (rows n s m).flatten = (table n s m).order := by
  change _ = serial s (bonds 3 n) m
  rw [rows,← List.flatMap_def]
  simp only [ticks,row,serial,line,product_as,List.map_flatMap,List.map_map,
    comp_def,Prod.swap,List.flatMap_assoc,List.flatMap_map]
  rfl

theorem row_mem (a : Tick s m) (i : Indices 3 n s m) :
    i ∈ row n a ↔ tick i = a := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    rfl
  rintro rfl
  exact List.mem_map.mpr ⟨i.2.1,sweep_mem _ _,rfl⟩

theorem row_length (l : List (Indices 3 n s m)) (h : l ∈ rows n s m) :
    l.length = (bonds 3 n).card := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  rw [row,List.length_map,sweep_length]

theorem rows_nd (n : ℕ) (s : ℝ) (m : ℕ) : (rows n s m).flatten.Nodup := by
  rw [rows_order]
  exact serial_nd s _ _

def Serial (h : Indices 3 n s m → Bool) :=
  ¬Rewind.bad (rows n s m) h

theorem Serial.single {h : Indices 3 n s m → Bool} (c : Serial h) (a : Tick s m) :
    ((row n a).filter h).length ≤ 1 :=
  le_of_not_gt fun y => c ⟨row n a,List.mem_map.mpr ⟨a,ticks_mem _,rfl⟩,y⟩

theorem Serial.unique {h : Indices 3 n s m → Bool} (c : Serial h)
    {i j : Indices 3 n s m} (b : tick i = tick j) (f : h i = true) (g : h j = true) :
    i = j := by
  have u := c.single (tick j)
  have e : i ∈ (row n (tick j)).filter h :=
    List.mem_filter.mpr ⟨(row_mem _ _).mpr b,f⟩
  have v : j ∈ (row n (tick j)).filter h :=
    List.mem_filter.mpr ⟨(row_mem _ _).mpr rfl,g⟩
  generalize (row n (tick j)).filter h = w at *
  match w with
  | [] => simp at e
  | [k] => simp only [List.mem_singleton] at e v; exact e.trans v.symm
  | _ :: _ :: _ => simp at u

end Gap.Sync

end PD3
