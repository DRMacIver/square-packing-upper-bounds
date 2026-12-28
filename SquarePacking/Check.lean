import SquarePacking.Geometry

/-!
# Certified ordered arithmetic interface

A one-sided interface for exact coordinate arithmetic. A test returning `true`
certifies the corresponding real inequality; returning `false` asserts nothing.
-/

namespace SquarePacking.Check

structure OrderTest (R : Type) where
  pos : R → Bool
  nn : R → Bool
  eq : R → R → Bool
  le : R → R → Bool

variable {R : Type} [Add R] [Sub R] [Mul R] [Neg R]

structure Sound (t : OrderTest R) where
  val : R → ℝ
  add : ∀ x y, val (x + y) = val x + val y
  sub : ∀ x y, val (x - y) = val x - val y
  mul : ∀ x y, val (x * y) = val x * val y
  neg : ∀ x, val (-x) = -val x
  pos : ∀ {x}, t.pos x = true → 0 < val x
  nn : ∀ {x}, t.nn x = true → 0 ≤ val x
  eq : ∀ {x y}, t.eq x y = true → val x = val y
  le : ∀ {x y}, t.le x y = true → val x ≤ val y

def integers : OrderTest ℤ where
  pos x := decide (0 < x)
  nn x := decide (0 ≤ x)
  eq x y := decide (x = y)
  le x y := decide (x ≤ y)

noncomputable def integerSound : Sound integers where
  val x := (x : ℝ)
  add := by simp
  sub := by simp
  mul := by simp
  neg := by simp
  pos := by simp [integers]
  nn := by simp [integers]
  eq := by simp [integers]
  le := by simp [integers]

variable {t : OrderTest R} (e : Sound t)

structure FaceData (R : Type) where
  d : R
  points : List (R × R)

def inner (n p : R × R) : R := n.1 * p.1 + n.2 * p.2

noncomputable def vector (n : R × R) : Point := (e.val n.1, e.val n.2)

noncomputable def pt (d : R) (p : R × R) : Point := (e.val p.1 / e.val d, e.val p.2 / e.val d)

noncomputable def face (p : FaceData R) : Face := p.points.map (pt e p.d)

theorem inner_dot (n p : R × R) (d : R) :
    dot (vector e n) (pt e d p) = e.val (inner n p) / e.val d := by
  simp only [dot_apply, inner, pt, vector, e.add, e.mul]
  ring

/-- A supporting line through level `v / p.d` in direction `n`. -/
def support (t : OrderTest R) (n : R × R) (v : R) (p q : FaceData R) : Bool :=
  t.pos (inner n n) &&
  p.points.all (fun a => t.le (inner n a) v) &&
  q.points.all (fun b => t.le (v * q.d) (inner n b * p.d))

theorem support_sound {n : R × R} {v : R} {p q : FaceData R}
    (hp : 0 < e.val p.d) (hq : 0 < e.val q.d)
    (h : support t n v p q) : Apart (region (face e p)) (region (face e q)) := by
  simp only [support, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hn, ha⟩, hb⟩ := h
  apply apart_of_vertices (vector e n) (e.val v / e.val p.d)
  · simpa only [dot_apply, vector, inner, e.add, e.mul] using e.pos hn
  · intro x hx
    obtain ⟨a, h, rfl⟩ := List.mem_map.mp hx
    rw [inner_dot]
    exact div_le_div_of_nonneg_right (e.le (ha _ h)) hp.le
  · intro x hx
    obtain ⟨b, h, rfl⟩ := List.mem_map.mp hx
    rw [inner_dot, div_le_div_iff₀ hp hq]
    simpa only [e.mul] using e.le (hb _ h)

end SquarePacking.Check
