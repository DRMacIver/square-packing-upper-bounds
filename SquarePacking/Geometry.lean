import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar unit-square packings

Defines feasibility of packing `n` closed unit squares with arbitrary real
translations and rotations inside the closed square `[0, L] × [0, L]` with
pairwise disjoint interiors. Boundary contact (at corners or along edges)
is permitted.
-/

namespace SquarePacking

open Set Filter Topology

noncomputable section

abbrev Point := ℝ × ℝ
abbrev Face := List Point

def region (p : Face) : Set Point := convexHull ℝ {x | x ∈ p}

theorem vertex_mem {p : Face} {x : Point} (hx : x ∈ p) : x ∈ region p :=
  subset_convexHull ℝ _ hx

theorem region_subset {p : Face} {s : Set Point} (hs : Convex ℝ s) :
    region p ⊆ s ↔ ∀ x ∈ p, x ∈ s :=
  ⟨fun h _ hx => h (vertex_mem hx), fun h => convexHull_min (fun _ hx => h _ hx) hs⟩

def dot (u : Point) : Point →ₗ[ℝ] ℝ where
  toFun x := u.1 * x.1 + u.2 * x.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' a x := by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; ring

theorem dot_apply (u x : Point) : dot u x = u.1 * x.1 + u.2 * x.2 := rfl

def turn (u : Point) : Point := (-u.2, u.1)

def box (w h : ℝ) : Set Point := Icc 0 w ×ˢ Icc 0 h

theorem box_mono {w h w' h' : ℝ} (hw : w ≤ w') (hh : h ≤ h') : box w h ⊆ box w' h' :=
  fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans hw⟩, ⟨hx.2.1, hx.2.2.trans hh⟩⟩

def Apart (p q : Set Point) : Prop := Disjoint (interior p) (interior q)

theorem Apart.symm {p q : Set Point} (h : Apart p q) : Apart q p := Disjoint.symm h

/-- Weak supporting inequalities suffice for disjoint interiors whenever the
separating normal is nonzero. -/
theorem strict_support {p : Set Point} {u x : Point} {t : ℝ} (hu : 0 < dot u u)
    (h : ∀ y ∈ p, dot u y ≤ t) (hx : x ∈ interior p) : dot u x < t := by
  have hc : Continuous (fun a : ℝ => x + a • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun a : ℝ => x + a • u) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have he : ∀ᶠ a : ℝ in 𝓝[>] 0, x + a • u ∈ p := ht (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨a, ha, hp⟩ := (he.and self_mem_nhdsWithin).exists
  have h' := h _ ha
  rw [map_add, map_smul, smul_eq_mul] at h'
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (mem_Ioi.mp hp) hu)) h'

theorem apart_of_support {p q : Set Point} (u : Point) (t : ℝ) (hu : 0 < dot u u)
    (hp : ∀ x ∈ p, dot u x ≤ t) (hq : ∀ y ∈ q, t ≤ dot u y) : Apart p q :=
  Set.disjoint_left.mpr fun _ hx hy =>
    (strict_support hu hp hx).not_ge (hq _ (interior_subset hy))

theorem apart_of_vertices {p q : Face} (u : Point) (t : ℝ) (hu : 0 < dot u u)
    (hp : ∀ x ∈ p, dot u x ≤ t) (hq : ∀ y ∈ q, t ≤ dot u y) : Apart (region p) (region q) := by
  have lp : region p ⊆ {x | dot u x ≤ t} :=
    (region_subset (convex_halfSpace_le (dot u).isLinear t)).mpr hp
  have lq : region q ⊆ {x | t ≤ dot u x} :=
    (region_subset (convex_halfSpace_ge (dot u).isLinear t)).mpr hq
  exact apart_of_support u t hu (fun _ hx => lp hx) (fun _ hx => lq hx)

structure Fits (container : Set Point) (pieces : List (Set Point)) : Prop where
  inside : ∀ p ∈ pieces, p ⊆ container
  separate : pieces.Pairwise Apart

theorem Fits.mono {c d : Set Point} {ps : List (Set Point)} (h : Fits c ps) (hcd : c ⊆ d) :
    Fits d ps := ⟨fun p hp => (h.inside p hp).trans hcd, h.separate⟩

/-- A closed unit square with corner `o` and unit edge vector `u`. -/
def square (o u : Point) : Face := [o, o + u, o + u + turn u, o + turn u]

def UnitSquare (s : Set Point) : Prop :=
  ∃ o u : Point, dot u u = 1 ∧ s = region (square o u)

/-- Pack `n` independently translated and rotated closed unit squares inside `container`. -/
def Feasible (shape : Set Point → Prop) (n : ℕ) (container : Set Point) : Prop :=
  ∃ ps : List (Set Point), ps.length = n ∧ (∀ p ∈ ps, shape p) ∧ Fits container ps

/-- `n` closed unit squares with arbitrary rotations fit in `[0, L] × [0, L]`. -/
def SquareFeasible (n : ℕ) (L : ℝ) : Prop := 0 ≤ L ∧ Feasible UnitSquare n (box L L)

theorem Feasible.mono {P : Set Point → Prop} {n : ℕ} {c d : Set Point}
    (h : Feasible P n c) (hcd : c ⊆ d) : Feasible P n d := by
  obtain ⟨ps, size, ok, pack⟩ := h
  exact ⟨ps, size, ok, pack.mono hcd⟩

theorem SquareFeasible.mono {n : ℕ} {s t : ℝ} (h : SquareFeasible n s) (hst : s ≤ t) :
    SquareFeasible n t := ⟨h.1.trans hst, h.2.mono (box_mono hst hst)⟩

end

end SquarePacking
