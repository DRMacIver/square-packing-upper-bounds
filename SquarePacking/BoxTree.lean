import SquarePacking.Pose

/-!
# Bounding-volume hierarchy checker for unit-square packings

Groups pieces inside integer bounding boxes (scaled by `Bounds.scale = 10^6`).
Disjoint box interiors certify separation of entire subtree Cartesian products;
only leaf pairs with overlapping boxes consume a 4-bit separating-axis hint.
-/

namespace SquarePacking.Check

structure Bounds where
  left : ℤ
  right : ℤ
  bottom : ℤ
  top : ℤ

namespace Bounds

def scale : ℤ := 1000000

def Covers (b : Bounds) (s : Set Point) : Prop :=
  ∀ z ∈ s, (b.left ≤ z.1 * (scale : ℝ) ∧ z.1 * (scale : ℝ) ≤ b.right) ∧
    b.bottom ≤ z.2 * (scale : ℝ) ∧ z.2 * (scale : ℝ) ≤ b.top

def includes (a b : Bounds) : Bool :=
  decide (a.left ≤ b.left) && decide (b.right ≤ a.right) &&
  decide (a.bottom ≤ b.bottom) && decide (b.top ≤ a.top)

def coarse (p q : Bounds) : Bool :=
  decide (p.right ≤ q.left) || decide (q.right ≤ p.left) ||
  decide (p.top ≤ q.bottom) || decide (q.top ≤ p.bottom)

variable {s t : Set Point} {a b : Bounds}

theorem Covers.lift (h : b.Covers s) (ok : a.includes b) : a.Covers s := by
  simp only [includes, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨l, r⟩, d⟩, u⟩ := ok
  intro z hz
  obtain ⟨⟨x, y⟩, p, q⟩ := h z hz
  exact ⟨⟨le_trans (by exact_mod_cast l) x, y.trans (by exact_mod_cast r)⟩,
    le_trans (by exact_mod_cast d) p, q.trans (by exact_mod_cast u)⟩

theorem horizontal (p : a.Covers s) (q : b.Covers t) (h : a.right ≤ b.left) : Apart s t := by
  have pos : 0 < (scale : ℝ) := by norm_num [scale]
  apply apart_of_support (1, 0) (b.left / (scale : ℝ)) (by norm_num [dot_apply])
  · intro z hz
    simpa [dot_apply] using (le_div_iff₀ pos).mpr ((p z hz).1.2.trans (by exact_mod_cast h))
  · intro z hz
    simpa [dot_apply] using (div_le_iff₀ pos).mpr (q z hz).1.1

theorem vertical (p : a.Covers s) (q : b.Covers t) (h : a.top ≤ b.bottom) : Apart s t := by
  have pos : 0 < (scale : ℝ) := by norm_num [scale]
  apply apart_of_support (0, 1) (b.bottom / (scale : ℝ)) (by norm_num [dot_apply])
  · intro z hz
    simpa [dot_apply] using (le_div_iff₀ pos).mpr ((p z hz).2.2.trans (by exact_mod_cast h))
  · intro z hz
    simpa [dot_apply] using (div_le_iff₀ pos).mpr (q z hz).2.1

theorem apart (p : a.Covers s) (q : b.Covers t) (h : coarse a b) : Apart s t := by
  simp only [coarse, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((l | r) | d) | u
  · exact horizontal p q l
  · exact (horizontal q p r).symm
  · exact vertical p q d
  · exact (vertical q p u).symm

end Bounds

namespace Pose

variable {R : Type} [Add R] [Sub R] [Mul R] [Neg R]
variable {t : OrderTest R} (e : Sound t)

def within (t : OrderTest R) (cast : ℤ → R) (b : Bounds) (p : Pose R) : Bool :=
  let u := cast Bounds.scale
  t.le (cast b.left * p.d) (p.left * u) &&
  t.le (p.right * u) (cast b.right * p.d) &&
  t.le (cast b.bottom * p.d) (p.y * u) &&
  t.le (p.top * u) (cast b.top * p.d)

theorem within_sound {cast : ℤ → R} {b : Bounds} {p : Pose R}
    (compat : ∀ z, e.val (cast z) = (z : ℝ))
    (hp : p.Good e) (h : p.within t cast b) : b.Covers (p.piece e) := by
  simp only [within, Bool.and_eq_true] at h
  obtain ⟨⟨⟨l, r⟩, d⟩, u⟩ := h
  have a := e.le l
  have c := e.le r
  have f := e.le d
  have g := e.le u
  simp only [e.mul, compat] at a c f g
  have positive : 0 < (Bounds.scale : ℝ) := by norm_num [Bounds.scale]
  intro z hz
  obtain ⟨⟨hl, hr⟩, hb, ht⟩ := hp.bounds z hz
  rw [div_le_iff₀ hp.pos] at hl hb
  rw [le_div_iff₀ hp.pos] at hr ht
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> apply le_of_mul_le_mul_right _ hp.pos
  · exact a.trans ((mul_le_mul_of_nonneg_right hl positive.le).trans_eq (by ring))
  · exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right hr positive.le).trans c)
  · exact f.trans ((mul_le_mul_of_nonneg_right hb positive.le).trans_eq (by ring))
  · exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right ht positive.le).trans g)

end Pose

inductive BoxTree (α : Type) where
  | leaf : Bounds → α → BoxTree α
  | fork : Bounds → ℕ → BoxTree α → BoxTree α → BoxTree α

namespace BoxTree

variable {α : Type}

def bounds : BoxTree α → Bounds
  | .leaf b _ | .fork b _ _ _ => b

def items : BoxTree α → List α
  | .leaf _ x => [x]
  | .fork _ _ p q => p.items ++ q.items

def count : BoxTree α → ℕ
  | .leaf _ _ => 1
  | .fork _ _ p q => p.count + q.count

theorem length_items (a : BoxTree α) : a.items.length = a.count := by
  induction a <;> simp_all [items, count]

inductive Fits (f : α → Set Point) (valid : α → Prop) : BoxTree α → Prop where
  | leaf {b x} : b.Covers (f x) → valid x → Fits f valid (.leaf b x)
  | fork {b k p q} : Fits f valid p → Fits f valid q → b.includes p.bounds → b.includes q.bounds →
      Fits f valid (.fork b k p q)

variable {valid : α → Prop} {f : α → Set Point} {a b : BoxTree α}

theorem Fits.enclosed (h : Fits f valid a) : ∀ x ∈ a.items, a.bounds.Covers (f x) := by
  induction h with
  | leaf v _ => simpa [items, bounds] using v
  | fork _ _ l r p q =>
    intro x hx
    simp only [items, List.mem_append] at hx
    exact hx.elim (fun z => (p x z).lift l) (fun z => (q x z).lift r)

/-- Simultaneous traversal of two bounding-volume hierarchies. Only overlapping
leaf pairs consume a 4-bit selector from `k`. -/
def cross (test : α → α → ℕ → Bool) : ℕ → BoxTree α → BoxTree α → ℕ → Option ℕ
  | 0, _, _, _ => none
  | n + 1, p, q, k =>
    if Bounds.coarse p.bounds q.bounds then some k
    else match p, q with
      | .fork _ _ x y, _ =>
        (cross test n q x k).bind (cross test n q y)
      | .leaf _ _, .fork _ _ x y =>
        (cross test n x p k).bind (cross test n y p)
      | .leaf _ x, .leaf _ y =>
        if test x y (k % 16) then some (k / 16) else none

def Separated (f : α → Set Point) (a b : BoxTree α) : Prop :=
  ∀ x ∈ a.items, ∀ y ∈ b.items, Apart (f x) (f y)

theorem Separated.symm (h : Separated f a b) : Separated f b a :=
  fun y hy x hx => (h x hx y hy).symm

theorem Separated.join {b₁ b₂ : BoxTree α} {u k}
    (h : Separated f a b₁) (g : Separated f a b₂) : Separated f a (.fork u k b₁ b₂) := by
  intro x hx y hy
  simp only [items, List.mem_append] at hy
  exact hy.elim (h x hx y) (g x hx y)

variable {test : α → α → ℕ → Bool}

theorem cross_sound (pair : ∀ x y i, valid x → valid y → test x y i → Apart (f x) (f y))
    {n k j : ℕ} (p : Fits f valid a) (q : Fits f valid b) (ok : cross test n a b k = some j) :
    Separated f a b := by
  induction n generalizing a b k j with
  | zero => simp [cross] at ok
  | succ n ih =>
    simp only [cross.eq_def test (n + 1)] at ok
    split at ok
    · rename_i h
      exact fun x hx y hy => Bounds.apart (p.enclosed x hx) (q.enclosed y hy) h
    cases p with
    | fork u v _ _ =>
      obtain ⟨_, l, r⟩ := Option.bind_eq_some_iff.mp ok
      exact ((ih q u l).join (ih q v r)).symm
    | leaf w a =>
      cases q with
      | fork u v _ _ =>
        obtain ⟨_, l, r⟩ := Option.bind_eq_some_iff.mp ok
        exact (ih u (.leaf w a) l).symm.join (ih v (.leaf w a) r).symm
      | leaf z b =>
        dsimp only at ok
        split at ok
        · rename_i h
          simpa [Separated, items] using pair _ _ _ a b h
        · contradiction

def check (leafTest : Bounds → α → Bool) (pair : α → α → ℕ → Bool) : BoxTree α → Bool
  | .leaf b x => leafTest b x
  | .fork u k p q =>
    u.includes p.bounds && u.includes q.bounds &&
    p.check leafTest pair && q.check leafTest pair && (cross pair 64 p q k).isSome

theorem sound {leafTest : Bounds → α → Bool} {pair : α → α → ℕ → Bool}
    {f : α → Set Point} {ok : α → Prop}
    (single : ∀ b x, leafTest b x → b.Covers (f x) ∧ ok x)
    (two : ∀ x y i, ok x → ok y → pair x y i → Apart (f x) (f y))
    {a : BoxTree α} (h : a.check leafTest pair) :
    a.Fits f ok ∧ (∀ x ∈ a.items, ok x) ∧ (a.items.map f).Pairwise Apart := by
  induction a with
  | leaf u x =>
    obtain ⟨v, w⟩ := single u x h
    exact ⟨.leaf v w, by simpa [items] using w, by simp [items]⟩
  | fork u k p q left right =>
    simp only [check, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨⟨p₁, q₁⟩, p₂⟩, q₂⟩, j, r⟩ := h
    obtain ⟨fp, gp, hp⟩ := left p₂
    obtain ⟨fq, hq_fit, hq⟩ := right q₂
    refine ⟨.fork fp fq p₁ q₁, ?_, ?_⟩
    · intro x hx
      exact (List.mem_append.mp hx).elim (gp x) (hq_fit x)
    rw [items, List.map_append, List.pairwise_append]
    refine ⟨hp, hq, ?_⟩
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact cross_sound two fp fq r a ha b hb

end BoxTree

namespace Pose

variable {R : Type} [Add R] [Sub R] [Mul R] [Neg R]
variable {t : OrderTest R} (e : Sound t)

def enclosed (t : OrderTest R) (cast : ℤ → R) (s d : R) (b : Bounds) (p : Pose R) : Bool :=
  p.valid t s d && p.within t cast b

def treeTest (t : OrderTest R) (cast : ℤ → R) (s d : R) (n : ℕ) (a : BoxTree (Pose R)) : Bool :=
  decide (a.count = n) && t.pos d && t.nn s &&
    a.check (enclosed t cast s d) (choose t)

theorem tree_sound {cast : ℤ → R} {s d : R} {n : ℕ} {a : BoxTree (Pose R)}
    (compat : ∀ z, e.val (cast z) = (z : ℝ))
    (h : treeTest t cast s d n a) : SquareFeasible n (e.val s / e.val d) := by
  simp only [treeTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨count, hd⟩, hs⟩, check⟩ := h
  let ok := fun p : Pose R =>
    p.Good e ∧ piece e p ⊆ box (e.val s / e.val d) (e.val s / e.val d)
  have leaf (b p) (v : enclosed t cast s d b p) : b.Covers (piece e p) ∧ ok p := by
    obtain ⟨w, u⟩ := Bool.and_eq_true_iff.mp v
    obtain ⟨good, inside⟩ := valid_sound e (e.pos hd) w
    exact ⟨within_sound e compat good u, good, inside⟩
  obtain ⟨_, g, r⟩ := BoxTree.sound leaf
    (fun _ _ _ p q v => choose_sound e p.1 q.1 v) check
  refine ⟨div_nonneg (e.nn hs) (e.pos hd).le, a.items.map (piece e), ?_, ?_, ?_, r⟩
  · rwa [List.length_map, BoxTree.length_items]
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (g p hp).1.unit
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (g p hp).2

end Pose

/-- Certify a rational packing of `n` unit squares inside `[0, s / d]²`. -/
theorem treeRational {n : ℕ} {s d : ℤ} (a : BoxTree (Pose ℤ))
    (h : Pose.treeTest integers id s d n a) : SquareFeasible n ((s : ℝ) / d) :=
  Pose.tree_sound integerSound (fun _ => rfl) h

end SquarePacking.Check
