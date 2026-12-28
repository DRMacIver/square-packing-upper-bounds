import SquarePacking.Check

/-!
# Unit-square pose validation and separating-axis tests

A `Pose` specifies a unit square by a common positive denominator `d`,
corner `(x / d, y / d)`, and unit edge vector `(u / d, v / d)` with `0 ≤ u, v`.
Every valid packing of rotated unit squares can be presented in this form.
-/

namespace SquarePacking.Check

structure Pose (R : Type) where
  d : R
  x : R
  y : R
  u : R
  v : R

variable {R : Type} [Add R] [Sub R] [Mul R] [Neg R]
variable {t : OrderTest R} (e : Sound t)

namespace Pose

def data (p : Pose R) : FaceData R :=
  ⟨p.d, [(p.x, p.y), (p.x + p.u, p.y + p.v), (p.x + p.u - p.v, p.y + p.v + p.u), (p.x - p.v, p.y + p.u)]⟩

def left (p : Pose R) : R := p.x - p.v
def right (p : Pose R) : R := p.x + p.u
def top (p : Pose R) : R := p.y + p.v + p.u

def valid (t : OrderTest R) (s d : R) (p : Pose R) : Bool :=
  t.pos p.d && t.nn p.u && t.nn p.v &&
  t.eq (p.u * p.u + p.v * p.v) (p.d * p.d) &&
  t.nn p.left && t.nn p.y && t.le (p.right * d) (s * p.d) && t.le (p.top * d) (s * p.d)

noncomputable def piece (p : Pose R) : Set Point := region (face e p.data)

theorem face_eq (p : Pose R) :
    face e p.data = square (pt e p.d (p.x, p.y)) (pt e p.d (p.u, p.v)) := by
  simp only [face, data, List.map_cons, List.map_nil, square, turn, pt, e.add, e.sub,
    Prod.mk_add_mk, List.cons.injEq, Prod.mk.injEq]
  simp [add_div, neg_div, sub_eq_add_neg]

structure Good (p : Pose R) : Prop where
  pos : 0 < e.val p.d
  unit : UnitSquare (piece e p)
  bounds : ∀ z ∈ piece e p,
    (e.val p.left / e.val p.d ≤ z.1 ∧ z.1 ≤ e.val p.right / e.val p.d) ∧
    e.val p.y / e.val p.d ≤ z.2 ∧ z.2 ≤ e.val p.top / e.val p.d

theorem valid_sound {s d : R} {p : Pose R} (hd : 0 < e.val d) (h : valid t s d p) :
    Good e p ∧ piece e p ⊆ box (e.val s / e.val d) (e.val s / e.val d) := by
  simp only [valid, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, hu⟩, hv⟩, hs⟩, hx⟩, hy⟩, hr⟩, ht⟩ := h
  have pos := e.pos hp
  have h1 := e.nn hu
  have h2 := e.nn hv
  have unit : UnitSquare (piece e p) := by
    have he := e.eq hs
    simp only [e.add, e.mul] at he
    refine ⟨_, _, ?_, congrArg region (face_eq e p)⟩
    simp only [dot_apply, pt]
    field_simp
    nlinarith
  have bounds : piece e p ⊆
      Set.Icc (e.val p.left / e.val p.d) (e.val p.right / e.val p.d) ×ˢ
      Set.Icc (e.val p.y / e.val p.d) (e.val p.top / e.val p.d) := by
    apply (region_subset ((convex_Icc _ _).prod (convex_Icc _ _))).mpr
    intro z hz
    simp only [face, data, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      simp only [pt, Set.mem_prod, Set.mem_Icc, left, right, top, e.add, e.sub] <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> apply div_le_div_of_nonneg_right _ pos.le <;> linarith
  refine ⟨⟨pos, unit, fun _ hz => bounds hz⟩, fun z hz => ?_⟩
  obtain ⟨⟨xl, xr⟩, yb, yt⟩ := bounds hz
  have x := e.le hr
  have y := e.le ht
  simp only [e.mul] at x y
  exact ⟨⟨(div_nonneg (e.nn hx) pos.le).trans xl, xr.trans ((div_le_div_iff₀ pos hd).mpr x)⟩,
    (div_nonneg (e.nn hy) pos.le).trans yb, yt.trans ((div_le_div_iff₀ pos hd).mpr y)⟩

theorem horiz {p q : Pose R} (hp : Good e p) (hq : Good e q)
    (h : t.le (p.right * q.d) (q.left * p.d)) : Apart (piece e p) (piece e q) := by
  have cut := (div_le_div_iff₀ hp.pos hq.pos).mpr (by simpa only [e.mul] using e.le h :
    e.val p.right * e.val q.d ≤ e.val q.left * e.val p.d)
  apply apart_of_support (1, 0) (e.val q.left / e.val q.d) (by norm_num [dot_apply])
  · intro z hz
    simpa [dot_apply] using (hp.bounds z hz).1.2.trans cut
  · intro z hz
    simpa [dot_apply] using (hq.bounds z hz).1.1

theorem vert {p q : Pose R} (hp : Good e p) (hq : Good e q)
    (h : t.le (p.top * q.d) (q.y * p.d)) : Apart (piece e p) (piece e q) := by
  have cut := (div_le_div_iff₀ hp.pos hq.pos).mpr (by simpa only [e.mul] using e.le h :
    e.val p.top * e.val q.d ≤ e.val q.y * e.val p.d)
  apply apart_of_support (0, 1) (e.val q.y / e.val q.d) (by norm_num [dot_apply])
  · intro z hz
    simpa [dot_apply] using (hp.bounds z hz).2.2.trans cut
  · intro z hz
    simpa [dot_apply] using (hq.bounds z hz).2.1

/-- The edge indices follow the vertex order in `Pose.data`. -/
def chooseEdge (t : OrderTest R) (p q : Pose R) (i : ℕ) : Bool :=
  match i with
  | 0 => support t (p.v, -p.u) (inner (p.v, -p.u) (p.x, p.y)) p.data q.data
  | 1 => support t (p.u, p.v) (inner (p.u, p.v) (p.x + p.u, p.y + p.v)) p.data q.data
  | 2 => support t (-p.v, p.u) (inner (-p.v, p.u) (p.x - p.v, p.y + p.u)) p.data q.data
  | _ => support t (-p.u, -p.v) (inner (-p.u, -p.v) (p.x, p.y)) p.data q.data

/-- Select one of the four coordinate separations or eight edge-normal separations. -/
def choose (t : OrderTest R) (p q : Pose R) (i : ℕ) : Bool :=
  match i with
  | 0 => t.le (p.right * q.d) (q.left * p.d)
  | 1 => t.le (q.right * p.d) (p.left * q.d)
  | 2 => t.le (p.top * q.d) (q.y * p.d)
  | 3 => t.le (q.top * p.d) (p.y * q.d)
  | j + 4 => if j < 4 then p.chooseEdge t q j else q.chooseEdge t p (j - 4)

theorem chooseEdge_sound {p q : Pose R} {i : ℕ} (hp : p.Good e) (hq : q.Good e)
    (h : p.chooseEdge t q i) : Apart (piece e p) (piece e q) := by
  unfold chooseEdge at h
  split at h <;> exact support_sound e hp.pos hq.pos h

theorem choose_sound {p q : Pose R} {i : ℕ} (hp : p.Good e) (hq : q.Good e)
    (h : p.choose t q i) : Apart (piece e p) (piece e q) := by
  unfold choose at h
  split at h
  · exact horiz e hp hq h
  · exact (horiz e hq hp h).symm
  · exact vert e hp hq h
  · exact (vert e hq hp h).symm
  · split at h
    · exact chooseEdge_sound e hp hq h
    · exact (chooseEdge_sound e hq hp h).symm

end Pose

end SquarePacking.Check
