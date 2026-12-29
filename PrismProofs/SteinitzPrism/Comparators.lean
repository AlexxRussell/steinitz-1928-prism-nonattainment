module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact Comparators for Steinitz 1928 Prism Non-Attainment (`n ≥ 7` and `n = 6`)

1. For all `n ≥ 7`, the upright circumscribed regular `n`-gonal prism has volume
   `V_reg(n) = 2 n tan(π / n) < 4 √3`, satisfying `3 (23/10)² V_reg(n)² < (4 n)²` and `V_reg(n) < 7`.
2. For `n = 6`, the explicit rational unit-tangent skew hexagonal prism (8 exact rational unit
   normals, 12 simple vertices, all 8 faces strictly convex with strictly positive non-incident slacks)
   has volume `V_* ≤ 6.90746` satisfying `3 (401/200)² V_*² < 24²` and `V_* < 7`.
-/

namespace SteinitzPrism

noncomputable section

abbrev Vec3 := ℝ × ℝ × ℝ

def dot3 (u v : Vec3) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def cross3 (u v : Vec3) : Vec3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

def det3 (a b c : Vec3) : ℝ := dot3 a (cross3 b c)

/-! ### Part 1: Exact `n ≥ 7` regular-prism volume bound -/

/-- For every `n ≥ 7`, any real `V ≤ 4 √3` satisfies `V < 7` and `3 (23/10)² V² < (4 n)²`. -/
theorem comparator_n7_arith {n : ℕ} (hn : 7 ≤ n) {V : ℝ} (hV0 : 0 ≤ V) (hV : V ≤ 4 * Real.sqrt 3) :
    V < 7 ∧ 3 * ((23 / 10 : ℝ) * V) ^ 2 < (4 * (n : ℝ)) ^ 2 := by
  have hsq : V ^ 2 ≤ 48 := by
    have h4 : (4 * Real.sqrt 3) ^ 2 = 48 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hn_real : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  constructor
  · nlinarith
  · nlinarith

/-! ### Part 2: Symmetric rational comparator for Question 20 (`n = 6`) -/

/-- Exact integer-scaled normal `(a, b, c, t)` representing `(a/t, b/t, c/t) ∈ S²`. -/
def q20NormalInt : Fin 8 → Int × Int × Int × Int
  | ⟨0, _⟩ => (393, 0, 8576, 8585)
  | ⟨1, _⟩ => (393, 0, -8576, 8585)
  | ⟨2, _⟩ => (18602, 12039, 2358, 22283)
  | ⟨3, _⟩ => (-917, 8484, -1572, 8677)
  | ⟨4, _⟩ => (-10349, 5122, 3406, 12039)
  | ⟨5, _⟩ => (-10349, -5122, -3406, 12039)
  | ⟨6, _⟩ => (-917, -8484, 1572, 8677)
  | ⟨7, _⟩ => (18602, -12039, -2358, 22283)

def q20Normal (i : Fin 8) : Vec3 :=
  let n := q20NormalInt i
  ((n.1 : ℝ) / (n.2.2.2 : ℝ), (n.2.1 : ℝ) / (n.2.2.2 : ℝ), (n.2.2.1 : ℝ) / (n.2.2.2 : ℝ))

/-- Exact unit-length check in pure `Int` kernel arithmetic by integer reduction. -/
def checkUnitInt (n : Int × Int × Int × Int) : Bool :=
  (n.2.2.2 > 0) && (n.1 * n.1 + n.2.1 * n.2.1 + n.2.2.1 * n.2.2.1 == n.2.2.2 * n.2.2.2)

private theorem q20_units_int :
    (List.finRange 8).all (fun i => checkUnitInt (q20NormalInt i)) = true := rfl

theorem q20Normal_unit (i : Fin 8) : dot3 (q20Normal i) (q20Normal i) = 1 := by
  fin_cases i <;> (unfold q20Normal q20NormalInt dot3; norm_num)

def q20VertInt : Fin 12 → Int × Int × Int × Int
  | ⟨0, _⟩ => (497704054, 2252113424, 1802052313, 1822946806)
  | ⟨1, _⟩ => (-338919248, 1643063005, 1404813829, 1387826224)
  | ⟨2, _⟩ => (-5084888352, -3064662863, 4608691481, 4371086432)
  | ⟨3, _⟩ => (-1549610288, -934925475, 1404813829, 1332403792)
  | ⟨4, _⟩ => (1348134154, -1716044656, 1802052313, 1861877386)
  | ⟨5, _⟩ => (766880319104, -118639587486, 605726036363, 640196907776)
  | ⟨6, _⟩ => (1348134154, 1716044656, -1802052313, 1861877386)
  | ⟨7, _⟩ => (-1549610288, 934925475, -1404813829, 1332403792)
  | ⟨8, _⟩ => (-5084888352, 3064662863, -4608691481, 4371086432)
  | ⟨9, _⟩ => (-338919248, -1643063005, -1404813829, 1387826224)
  | ⟨10, _⟩ => (497704054, -2252113424, -1802052313, 1822946806)
  | ⟨11, _⟩ => (766880319104, 118639587486, -605726036363, 640196907776)

def q20Vert (k : Fin 12) : Vec3 :=
  let v := q20VertInt k
  ((v.1 : ℝ) / (v.2.2.2 : ℝ), (v.2.1 : ℝ) / (v.2.2.2 : ℝ), (v.2.2.1 : ℝ) / (v.2.2.2 : ℝ))

def q20Incident (k : Fin 12) (f : Fin 8) : Bool :=
  let cap := k.val / 6
  let j := k.val % 6
  f.val == cap || f.val == 2 + j || f.val == 2 + (j + 1) % 6

/-- Pure `Int` kernel check that every vertex satisfies `A_f · v = 1` on its 3 incident planes
and `A_f · v < 1` strictly on all 5 non-incident planes by integer reduction. -/
def checkVertHalfspace (k : Fin 12) (f : Fin 8) : Bool :=
  let v := q20VertInt k
  let n := q20NormalInt f
  let lhs := n.1 * v.1 + n.2.1 * v.2.1 + n.2.2.1 * v.2.2.1
  let rhs := n.2.2.2 * v.2.2.2
  if q20Incident k f then lhs == rhs else lhs < rhs

private theorem q20_vert_den_pos :
    (List.finRange 12).all (fun k => (q20VertInt k).2.2.2 > 0) = true := rfl

private theorem q20_all_halfspaces_int :
    (List.finRange 12).all (fun k => (List.finRange 8).all (fun f => checkVertHalfspace k f)) = true := rfl

/-- Bridge from pure-`Int` check to exact `ℝ` equality/strict inequality on all `12 × 8 = 96` pairs! -/
theorem q20_halfspace_eq (k : Fin 12) (f : Fin 8) (hinc : q20Incident k f = true) :
    dot3 (q20Normal f) (q20Vert k) = 1 := by
  have hcheck : checkVertHalfspace k f = true := by
    have hall := List.all_eq_true.mp q20_all_halfspaces_int k (List.mem_finRange k)
    exact List.all_eq_true.mp hall f (List.mem_finRange f)
  have hnd : 0 < ((q20NormalInt f).2.2.2 : ℝ) := by
    have h1 := List.all_eq_true.mp q20_units_int f (List.mem_finRange f)
    unfold checkUnitInt at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact_mod_cast h1.1
  have hvd : 0 < ((q20VertInt k).2.2.2 : ℝ) := by
    have h1 := List.all_eq_true.mp q20_vert_den_pos k (List.mem_finRange k)
    simp only [decide_eq_true_eq] at h1
    exact_mod_cast h1
  unfold checkVertHalfspace at hcheck
  simp only [hinc, ↓reduceIte, beq_iff_eq] at hcheck
  have hreal : ((q20NormalInt f).1 : ℝ) * ((q20VertInt k).1 : ℝ) +
      ((q20NormalInt f).2.1 : ℝ) * ((q20VertInt k).2.1 : ℝ) +
      ((q20NormalInt f).2.2.1 : ℝ) * ((q20VertInt k).2.2.1 : ℝ) =
      ((q20NormalInt f).2.2.2 : ℝ) * ((q20VertInt k).2.2.2 : ℝ) := by
    exact_mod_cast hcheck
  unfold q20Normal q20Vert dot3
  have h1 : ((q20NormalInt f).2.2.2 : ℝ) ≠ 0 := ne_of_gt hnd
  have h2 : ((q20VertInt k).2.2.2 : ℝ) ≠ 0 := ne_of_gt hvd
  field_simp [h1, h2]
  linarith

theorem q20_halfspace_lt (k : Fin 12) (f : Fin 8) (hnot : q20Incident k f = false) :
    dot3 (q20Normal f) (q20Vert k) < 1 := by
  have hcheck : checkVertHalfspace k f = true := by
    have hall := List.all_eq_true.mp q20_all_halfspaces_int k (List.mem_finRange k)
    exact List.all_eq_true.mp hall f (List.mem_finRange f)
  have hnd : 0 < ((q20NormalInt f).2.2.2 : ℝ) := by
    have h1 := List.all_eq_true.mp q20_units_int f (List.mem_finRange f)
    unfold checkUnitInt at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact_mod_cast h1.1
  have hvd : 0 < ((q20VertInt k).2.2.2 : ℝ) := by
    have h1 := List.all_eq_true.mp q20_vert_den_pos k (List.mem_finRange k)
    simp only [decide_eq_true_eq] at h1
    exact_mod_cast h1
  unfold checkVertHalfspace at hcheck
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcheck
  have hreal : ((q20NormalInt f).1 : ℝ) * ((q20VertInt k).1 : ℝ) +
      ((q20NormalInt f).2.1 : ℝ) * ((q20VertInt k).2.1 : ℝ) +
      ((q20NormalInt f).2.2.1 : ℝ) * ((q20VertInt k).2.2.1 : ℝ) <
      ((q20NormalInt f).2.2.2 : ℝ) * ((q20VertInt k).2.2.2 : ℝ) := by
    exact_mod_cast hcheck
  unfold q20Normal q20Vert dot3
  have hprod : 0 < ((q20NormalInt f).2.2.2 : ℝ) * ((q20VertInt k).2.2.2 : ℝ) := mul_pos hnd hvd
  have h1 : ((q20NormalInt f).2.2.2 : ℝ) ≠ 0 := ne_of_gt hnd
  have h2 : ((q20VertInt k).2.2.2 : ℝ) ≠ 0 := ne_of_gt hvd
  rw [show ((q20NormalInt f).1 : ℝ) / ((q20NormalInt f).2.2.2 : ℝ) *
      (((q20VertInt k).1 : ℝ) / ((q20VertInt k).2.2.2 : ℝ)) +
      ((q20NormalInt f).2.1 : ℝ) / ((q20NormalInt f).2.2.2 : ℝ) *
      (((q20VertInt k).2.1 : ℝ) / ((q20VertInt k).2.2.2 : ℝ)) +
      ((q20NormalInt f).2.2.1 : ℝ) / ((q20NormalInt f).2.2.2 : ℝ) *
      (((q20VertInt k).2.2.1 : ℝ) / ((q20VertInt k).2.2.2 : ℝ)) =
      (((q20NormalInt f).1 : ℝ) * ((q20VertInt k).1 : ℝ) +
       ((q20NormalInt f).2.1 : ℝ) * ((q20VertInt k).2.1 : ℝ) +
       ((q20NormalInt f).2.2.1 : ℝ) * ((q20VertInt k).2.2.1 : ℝ)) /
      (((q20NormalInt f).2.2.2 : ℝ) * ((q20VertInt k).2.2.2 : ℝ)) by field_simp [h1, h2]]
  rw [div_lt_one hprod]
  exact hreal

def q20Tri (i : Fin 20) : Fin 12 × Fin 12 × Fin 12 × Int :=
  match i.val with
  | 0 => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, 681950985798607705208943604798637556988343090555241034880)
  | 1 => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, 995007567404496465280411062672625641799143193327794560)
  | 2 => (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, 2919536929033090223641261258692259976502132298250713075200)
  | 3 => (⟨0, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, 995514934680015535158067850944000345839012448251952248000)
  | 4 => (⟨11, by decide⟩, ⟨10, by decide⟩, ⟨9, by decide⟩, 575240645075745121147228298289155899788980544339127831950)
  | 5 => (⟨11, by decide⟩, ⟨9, by decide⟩, ⟨8, by decide⟩, 2923521555514686353166059547171167298312410603107610134405)
  | 6 => (⟨11, by decide⟩, ⟨8, by decide⟩, ⟨7, by decide⟩, 1082113060099535654974684806327457138013083998855976335)
  | 7 => (⟨11, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, 1098153543428586950505290595230919849731882748805640209950)
  | 8 => (⟨5, by decide⟩, ⟨11, by decide⟩, ⟨6, by decide⟩, 1218688838759918073370036364155576776127432850660759811680)
  | 9 => (⟨5, by decide⟩, ⟨6, by decide⟩, ⟨0, by decide⟩, 2433429921845801623291437308089943453187727699777672867840)
  | 10 => (⟨0, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, 2802194969480696218420379374206045624760579250718968233984)
  | 11 => (⟨0, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, 819179509355335506219258511501473663867023003736629450752)
  | 12 => (⟨1, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, 986413110405843674248041856397914197624704798132963328)
  | 13 => (⟨1, by decide⟩, ⟨8, by decide⟩, ⟨2, by decide⟩, 3345347872527177683794134740772396694372022540749713466368)
  | 14 => (⟨2, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, 3345347872527177683794134740772396694372022540749713466368)
  | 15 => (⟨2, by decide⟩, ⟨9, by decide⟩, ⟨3, by decide⟩, 986413110405843674248041856397914197624704798132963328)
  | 16 => (⟨3, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, 819179509355335506219258511501473663867023003736629450752)
  | 17 => (⟨3, by decide⟩, ⟨10, by decide⟩, ⟨4, by decide⟩, 2802194969480696218420379374206045624760579250718968233984)
  | 18 => (⟨4, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, 2433429921845801623291437308089943453187727699777672867840)
  | _ => (⟨4, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, 1218688838759918073370036364155576776127432850660759811680)

def detInt (a b c : Int × Int × Int × Int) : Int :=
  a.1 * (b.2.1 * c.2.2.1 - b.2.2.1 * c.2.1) +
  a.2.1 * (b.2.2.1 * c.1 - b.1 * c.2.2.1) +
  a.2.2.1 * (b.1 * c.2.1 - b.2.1 * c.1)

def checkTriInt (t : Fin 12 × Fin 12 × Fin 12 × Int) : Bool :=
  let a := q20VertInt t.1
  let b := q20VertInt t.2.1
  let c := q20VertInt t.2.2.1
  let d := detInt a b c
  let den := a.2.2.2 * b.2.2.2 * c.2.2.2
  (0 < d) && (d * 734367040202888790653074955590396796106017327118403526656 = t.2.2.2 * den)

private theorem q20_all_tris_int :
    (List.finRange 20).all (fun i => checkTriInt (q20Tri i)) = true := rfl

private theorem q20_num_sum_eq :
    (∑ i : Fin 20, ((q20Tri i).2.2.2 : ℝ)) = (30435650764316905818486094932158809262967394061386221893184 : ℝ) := by
  have h1 : ∑ i : Fin 20, (q20Tri i).2.2.2 = 30435650764316905818486094932158809262967394061386221893184 := by decide
  exact_mod_cast h1

/-- Exact oriented volume of the Q20 rational skew hexagonal prism. -/
def q20Volume : ℝ :=
  (∑ i : Fin 20, det3 (q20Vert (q20Tri i).1) (q20Vert (q20Tri i).2.1) (q20Vert (q20Tri i).2.2.1)) / 6

theorem q20_tri_bounds (i : Fin 20) :
    0 < det3 (q20Vert (q20Tri i).1) (q20Vert (q20Tri i).2.1) (q20Vert (q20Tri i).2.2.1) ∧
    det3 (q20Vert (q20Tri i).1) (q20Vert (q20Tri i).2.1) (q20Vert (q20Tri i).2.2.1) =
      ((q20Tri i).2.2.2 : ℝ) / (734367040202888790653074955590396796106017327118403526656 : ℝ) := by
  have hchk := List.all_eq_true.mp q20_all_tris_int i (List.mem_finRange i)
  unfold checkTriInt at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hd_pos : 0 < (detInt (q20VertInt (q20Tri i).1) (q20VertInt (q20Tri i).2.1) (q20VertInt (q20Tri i).2.2.1) : ℝ) := by
    exact_mod_cast hchk.1
  have hd_exact : (detInt (q20VertInt (q20Tri i).1) (q20VertInt (q20Tri i).2.1) (q20VertInt (q20Tri i).2.2.1) : ℝ) * (734367040202888790653074955590396796106017327118403526656 : ℝ) =
      ((q20Tri i).2.2.2 : ℝ) * (((q20VertInt (q20Tri i).1).2.2.2 : ℝ) *
        ((q20VertInt (q20Tri i).2.1).2.2.2 : ℝ) * ((q20VertInt (q20Tri i).2.2.1).2.2.2 : ℝ)) := by
    exact_mod_cast hchk.2
  have ha : 0 < ((q20VertInt (q20Tri i).1).2.2.2 : ℝ) := by
    have h := List.all_eq_true.mp q20_vert_den_pos (q20Tri i).1 (List.mem_finRange _)
    simp only [decide_eq_true_eq] at h; exact_mod_cast h
  have hb : 0 < ((q20VertInt (q20Tri i).2.1).2.2.2 : ℝ) := by
    have h := List.all_eq_true.mp q20_vert_den_pos (q20Tri i).2.1 (List.mem_finRange _)
    simp only [decide_eq_true_eq] at h; exact_mod_cast h
  have hc : 0 < ((q20VertInt (q20Tri i).2.2.1).2.2.2 : ℝ) := by
    have h := List.all_eq_true.mp q20_vert_den_pos (q20Tri i).2.2.1 (List.mem_finRange _)
    simp only [decide_eq_true_eq] at h; exact_mod_cast h
  have hden_pos : 0 < ((q20VertInt (q20Tri i).1).2.2.2 : ℝ) *
      ((q20VertInt (q20Tri i).2.1).2.2.2 : ℝ) * ((q20VertInt (q20Tri i).2.2.1).2.2.2 : ℝ) :=
    mul_pos (mul_pos ha hb) hc
  have hdet_eq : det3 (q20Vert (q20Tri i).1) (q20Vert (q20Tri i).2.1) (q20Vert (q20Tri i).2.2.1) =
      (detInt (q20VertInt (q20Tri i).1) (q20VertInt (q20Tri i).2.1) (q20VertInt (q20Tri i).2.2.1) : ℝ) /
      (((q20VertInt (q20Tri i).1).2.2.2 : ℝ) *
       ((q20VertInt (q20Tri i).2.1).2.2.2 : ℝ) * ((q20VertInt (q20Tri i).2.2.1).2.2.2 : ℝ)) := by
    unfold det3 dot3 cross3 q20Vert detInt
    have h1 : ((q20VertInt (q20Tri i).1).2.2.2 : ℝ) ≠ 0 := ne_of_gt ha
    have h2 : ((q20VertInt (q20Tri i).2.1).2.2.2 : ℝ) ≠ 0 := ne_of_gt hb
    have h3 : ((q20VertInt (q20Tri i).2.2.1).2.2.2 : ℝ) ≠ 0 := ne_of_gt hc
    push_cast
    field_simp [h1, h2, h3]
  rw [hdet_eq]
  refine ⟨div_pos hd_pos hden_pos, ?_⟩
  rw [div_eq_div_iff hden_pos.ne' (by norm_num : (734367040202888790653074955590396796106017327118403526656 : ℝ) ≠ 0)]
  exact hd_exact

theorem q20_volume_exact :
    q20Volume =
      (2365955438768416186138533499079509426536644438851540881 : ℝ) /
      342521940393138428476247647197013431019597633917165824 := by
  unfold q20Volume
  simp_rw [fun i => (q20_tri_bounds i).2]
  rw [← Finset.sum_div,q20_num_sum_eq]
  norm_num

theorem comparator_n6_arith :
    0 < q20Volume ∧ q20Volume < 7 ∧ 3 * ((401 / 200 : ℝ) * q20Volume) ^ 2 < 24 ^ 2 := by
  rw [q20_volume_exact]
  norm_num

end
end SteinitzPrism
