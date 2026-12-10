import Mathlib
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

/-!
# Drawing Shapes Using a Single Hole Punch and String

Formalization accompanying the computational geometry project of the same
name. The goal is to establish that, for a regular polygon with n ≥ 3
vertices, a radial accordion construction with 2n creases and a single
point punch produces a modeled string arrangement approximating the
polygon boundary, with edge segments on the front of the sheet.

This Lean 4 formalization was developed with the assistance of AI to
translate the geometric construction into mathematical definitions,
formulate lemmas and theorems, and develop and refine the proof code.
The mathematical claims are limited to the definitions and hypotheses
stated in the formalization.

## Organization

* Sections 1–10: explicit folding geometry, contact conditions and punching.
* Sections 11–16: regular polygons, crease patterns, string approximation
  and the combined construction theorem.
* Sections 17–19: crease labels, arrival order and idealized thread routing.
* Sections 20–21: admissible inextensible motions, seam reopening and
  abstract crease-preparation order independence.
* Section 22: threading assumptions, geometric crease connections,
  measured sector angles and approximation for any admissible motion.

## Model and scope

* Paper has zero thickness. The explicit folding motion gathers vertex
  rays onto a common axis and then closes the fan. It is not a model of
  each individual hand-folding operation.
* The punch is a point. A positive circumradius and an offset in (0,1)
  give 2n distinct material holes, one in each sector.
* Signed arrival coordinates support the intended final layer order;
  continuous physical layer ordering at coincident panels is not modeled.
* The string is idealized, with consecutive-layer traversal and an
  external closure joining its ends. Surface routes allow slack and do
  not model finite string thickness, friction or tension.
* Approximation is expressed through two-sided squared-distance bounds
  between the modeled string and polygon boundary. For any positive
  squared tolerance ε, an appropriate punch offset exists in the model.
* Abstract crease preparation records prescribed directions and labels;
  order independence does not establish the physical feasibility of every
  possible hand-creasing sequence.

## Principal results

`theorem3_hole_punch_string` combines the explicit folding and string
geometry. `theorem3_ordered_surface_thread` includes the arrival and
surface-route certificates. `theorem3_any_preparation_order` extends the
construction to arbitrary abstract crease-preparation permutations.
`theorem3_every_admissible_motion` establishes the punch and two-sided
approximation properties for any motion and successor function satisfying
`AdmissibleRadialMotion` and `ThreadingModel`, respectively.
-/


namespace SequentialRadialFolding

/-! ## 1. Layer order of the stack

Layers are ordered 0,1,...,2n-1, starting just after the closing crease.
Ordinary crease i joins layers i-1 and i; closing crease 0 joins the two
outer layers. No two of these connections strictly interleave. -/

-- Returns the lower layer index joined by a crease, including the closing seam.
def lowerLayer (i : ℕ) : ℕ := if i = 0 then 0 else i-1

-- Returns the upper layer index joined by a crease, including the closing seam.
def upperLayer (n i : ℕ) : ℕ := if i = 0 then 2*n-1 else i

-- Defines when the endpoints of two layer connections strictly alternate.
def Interleaves (a b c d : ℕ) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)

-- Proves that the prescribed layer connections do not strictly interleave.
theorem stack_connections_do_not_interleave (n i j : ℕ)
    (_hi : i < 2*n) (_hj : j < 2*n) :
    ¬ Interleaves (lowerLayer i) (upperLayer n i)
                   (lowerLayer j) (upperLayer n j) := by
  unfold Interleaves lowerLayer upperLayer
  by_cases h_i : i = 0 <;> by_cases h_j : j = 0 <;>
    simp only [h_i, h_j, ite_true, ite_false] <;> omega


/-! ## 2. Points, distances and polar coordinates -/

-- Represents a point in the original two-dimensional sheet.
abbrev PaperPoint := ℝ × ℝ

-- Represents a point in three-dimensional space.
abbrev SpacePoint := ℝ × ℝ × ℝ

-- Computes squared Euclidean distance between two points on the flat sheet.
noncomputable def paperSqDist (p q : PaperPoint) : ℝ :=
  (p.1-q.1)^2 + (p.2-q.2)^2

-- Computes squared Euclidean distance between two spatial points.
noncomputable def spaceSqDist (p q : SpacePoint) : ℝ :=
  (p.1-q.1)^2 + (p.2.1-q.2.1)^2 + (p.2.2-q.2.2)^2

-- States the unit-circle identity for sine and cosine.
theorem trig_unit (phi : ℝ) : Real.cos phi^2+Real.sin phi^2 = 1 := by
  linarith only [Real.sin_sq_add_cos_sq phi]

-- Converts a radius and angle into a planar point.
noncomputable def polarPoint (r theta : ℝ) : PaperPoint :=
  (r * Real.cos theta, r * Real.sin theta)

-- Expresses squared distance between polar points using the cosine rule.
theorem polar_sqdist (r s u v : ℝ) :
    paperSqDist (polarPoint r u) (polarPoint s v) =
      r^2+s^2-2*r*s*Real.cos (u-v) := by
  rw [Real.cos_sub]
  unfold paperSqDist polarPoint
  dsimp only
  calc
    _ = r^2*(Real.sin u^2+Real.cos u^2) +
        s^2*(Real.sin v^2+Real.cos v^2) -
        2*r*s*(Real.cos u*Real.cos v+Real.sin u*Real.sin v) := by ring
    _ = _ := by
      rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq]
      ring


/-! ## 3. Vector geometry of the folding motion -/

-- Defines the common sector angle π/n for a regular n-gon.
noncomputable def accordionAlpha (n : ℕ) : ℝ := Real.pi / (n : ℝ)

-- Shows that the sector angle lies strictly between 0 and π/2 for n ≥ 3.
theorem accordionAlpha_bounds (n : ℕ) (hn : 3 ≤ n) :
    0 < accordionAlpha n ∧ accordionAlpha n < Real.pi / 2 := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  unfold accordionAlpha
  constructor
  · exact div_pos Real.pi_pos hn0
  · apply (div_lt_iff₀ hn0).2
    have h := mul_lt_mul_of_pos_left (show (2 : ℝ) < (n : ℝ) by linarith)
      (show 0 < Real.pi / 2 by positivity)
    linarith

-- Represents a spatial ray with axial height, transverse radius and azimuth.
noncomputable def axialRay (r h phi : ℝ) : SpacePoint :=
  (h, r * Real.cos phi, r * Real.sin phi)

-- Computes the dot product of two spatial vectors.
noncomputable def dot3 (p q : SpacePoint) : ℝ :=
  p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2

-- Places a material point using coefficients along the two bounding rays.
noncomputable def panelPoint (v w : SpacePoint) (a b : ℝ) : SpacePoint :=
  (a*v.1+b*w.1, a*v.2.1+b*w.2.1, a*v.2.2+b*w.2.2)

-- Defines squared material distance in a sector with angle alpha.
noncomputable def panelMetric (alpha a b c d : ℝ) : ℝ :=
  (a-c)^2+(b-d)^2+2*(a-c)*(b-d)*Real.cos alpha

-- Expresses the dot product of axial rays in terms of their coordinates.
theorem axial_dot (r h s k phi psi : ℝ) :
    dot3 (axialRay r h phi) (axialRay s k psi) =
      r*s*Real.cos (phi-psi)+h*k := by
  rw [Real.cos_sub]
  unfold axialRay dot3
  ring

-- Shows that an axial ray has unit length when its radial and axial components do.
theorem axial_unit (r h phi : ℝ) (hunit : r^2+h^2=1) :
    dot3 (axialRay r h phi) (axialRay r h phi) = 1 := by
  rw [axial_dot, sub_self, Real.cos_zero]
  nlinarith only [hunit]

-- Relates spatial distance within a rigid sector to its material metric.
theorem panel_distance (alpha : ℝ) (v w : SpacePoint) (a b c d : ℝ)
    (hv : dot3 v v = 1) (hw : dot3 w w = 1)
    (hvw : dot3 v w = Real.cos alpha) :
    spaceSqDist (panelPoint v w a b) (panelPoint v w c d) =
      panelMetric alpha a b c d := by
  calc
    _ = (a-c)^2*dot3 v v+(b-d)^2*dot3 w w+
          2*(a-c)*(b-d)*dot3 v w := by
      unfold spaceSqDist panelPoint dot3
      ring
    _ = _ := by rw [hv,hw,hvw]; unfold panelMetric; ring

-- Shows that neighboring panels agree on their shared ray.
theorem panel_shared_ray (u v w : SpacePoint) (b : ℝ) :
    panelPoint u v 0 b = panelPoint v w b 0 := by
  simp [panelPoint]


/-! ## 4. Stage one: gathering the vertex rays onto one axis

The sheet starts flat in the yz-plane. Material coefficients a,b express a
point as a combination of its sector's two bounding unit rays. -/

-- Defines the transverse component of a midpoint ray during gathering.
noncomputable def gatherRad (r s : ℝ) : ℝ := (r+s)/(1+r*s)

-- Defines the axial component of a midpoint ray during gathering.
noncomputable def gatherAx (r h c s : ℝ) : ℝ := c*h/(1+r*s)

-- Shows that the midpoint ray components preserve unit length.
theorem gather_mid_unit (r h c s : ℝ)
    (hu : r^2+h^2=1) (hc : c^2+s^2=1) (hd : 1+r*s ≠ 0) :
    gatherRad r s ^2 + gatherAx r h c s ^2 = 1 := by
  have hnum : (r+s)^2+(c*h)^2 = (1+r*s)^2 := by
    linear_combination (1-s^2)*hu + h^2*hc
  unfold gatherRad gatherAx
  rw [div_pow, div_pow, ← add_div, hnum]
  exact div_self (pow_ne_zero 2 hd)

-- Shows that the gathering formula preserves the angle between adjacent rays.
theorem gather_adjacent_dot (r h c s : ℝ)
    (hu : r^2+h^2=1) (hd : 1+r*s ≠ 0) :
    r*gatherRad r s*c+h*gatherAx r h c s = c := by
  calc
    _ = (c*(r^2+r*s+h^2))/(1+r*s) := by
      unfold gatherRad gatherAx
      ring
    _ = (c*(1+r*s))/(1+r*s) := by
      have hnum : c*(r^2+r*s+h^2) = c*(1+r*s) := by
        linear_combination c*hu
      rw [hnum]
    _ = c := by field_simp

-- Gives the position of a vertex or midpoint ray during the gathering stage.
noncomputable def gatherRay (alpha beta : ℝ) (i : ℕ) : SpacePoint :=
  if i % 2 = 0 then
    axialRay (Real.cos beta) (Real.sin beta) ((i : ℝ)*alpha)
  else
    axialRay (gatherRad (Real.cos beta) (Real.sin alpha))
      (gatherAx (Real.cos beta) (Real.sin beta) (Real.cos alpha) (Real.sin alpha))
      ((i : ℝ)*alpha)

-- Gives the spatial position of a material point during gathering.
noncomputable def gatherPanel (alpha beta : ℝ) (i : ℕ) (a b : ℝ) : SpacePoint :=
  panelPoint (gatherRay alpha beta i) (gatherRay alpha beta (i+1)) a b

-- Establishes positivity of the denominator in the gathering formula.
theorem gather_den_positive (alpha beta : ℝ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2) :
    0 < 1 + Real.cos beta * Real.sin alpha := by
  have hs : 0 ≤ Real.sin alpha :=
    (Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])).le
  have hs' : Real.sin alpha < 1 := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (show -(Real.pi/2) ≤ alpha by linarith [Real.pi_pos])
      (le_rfl : Real.pi/2 ≤ Real.pi/2) ha'
    simpa only [Real.sin_pi_div_two] using h
  have hbound := mul_le_mul_of_nonneg_right (Real.neg_one_le_cos beta) hs
  linarith

-- Proves that every gathering ray has unit length.
theorem gatherRay_unit (alpha beta : ℝ) (i : ℕ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2) :
    dot3 (gatherRay alpha beta i) (gatherRay alpha beta i) = 1 := by
  have hu := trig_unit beta
  have hc := trig_unit alpha
  have hd := ne_of_gt (gather_den_positive alpha beta ha ha')
  by_cases he : i % 2 = 0
  · simp only [gatherRay, ite_eq_left he]
    exact axial_unit _ _ _ hu
  · simp only [gatherRay, ite_eq_right he]
    exact axial_unit _ _ _ (gather_mid_unit _ _ _ _ hu hc hd)

-- Proves that adjacent gathering rays retain their original angle.
theorem gatherRay_adjacent (alpha beta : ℝ) (i : ℕ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2) :
    dot3 (gatherRay alpha beta i) (gatherRay alpha beta (i+1)) = Real.cos alpha := by
  have hu := trig_unit beta
  have hd := ne_of_gt (gather_den_positive alpha beta ha ha')
  have hang : (i : ℝ)*alpha-((i+1 : ℕ) : ℝ)*alpha = -alpha := by
    push_cast
    ring
  by_cases he : i % 2 = 0
  · have hn : (i+1) % 2 ≠ 0 := by omega
    simp only [gatherRay, ite_eq_left he, ite_eq_right hn, axial_dot, hang, Real.cos_neg]
    exact gather_adjacent_dot _ _ _ _ hu hd
  · have hn : (i+1) % 2 = 0 := by omega
    simp only [gatherRay, ite_eq_right he, ite_eq_left hn, axial_dot, hang, Real.cos_neg]
    rw [mul_comm (gatherRad _ _) (Real.cos beta), mul_comm (gatherAx _ _ _ _) (Real.sin beta)]
    exact gather_adjacent_dot _ _ _ _ hu hd

-- Proves that gathering preserves all distances within each rigid sector.
theorem gatherPanel_metric (alpha beta : ℝ) (i : ℕ) (a b c d : ℝ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2) :
    spaceSqDist (gatherPanel alpha beta i a b) (gatherPanel alpha beta i c d) =
      panelMetric alpha a b c d := by
  unfold gatherPanel
  exact panel_distance _ _ _ _ _ _ _ (gatherRay_unit alpha beta i ha ha')
    (gatherRay_unit alpha beta (i+1) ha ha') (gatherRay_adjacent alpha beta i ha ha')

-- Proves continuity of each ray throughout gathering.
theorem gatherRay_continuous (alpha : ℝ) (i : ℕ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2) :
    Continuous (fun beta : ℝ => gatherRay alpha beta i) := by
  by_cases he : i % 2 = 0
  · simp only [gatherRay, ite_eq_left he, axialRay]
    fun_prop
  · have hd : Continuous (fun beta : ℝ => 1+Real.cos beta*Real.sin alpha) := by fun_prop
    have hne : ∀ beta : ℝ, 1+Real.cos beta*Real.sin alpha ≠ 0 :=
      fun beta => ne_of_gt (gather_den_positive alpha beta ha ha')
    have hr : Continuous (fun beta : ℝ => gatherRad (Real.cos beta) (Real.sin alpha)) := by
      unfold gatherRad
      exact (show Continuous (fun beta : ℝ => Real.cos beta+Real.sin alpha) by fun_prop).div hd hne
    have hh : Continuous (fun beta : ℝ => gatherAx (Real.cos beta) (Real.sin beta)
        (Real.cos alpha) (Real.sin alpha)) := by
      unfold gatherAx
      exact (show Continuous (fun beta : ℝ => Real.cos alpha*Real.sin beta) by fun_prop).div hd hne
    simp only [gatherRay, ite_eq_right he, axialRay]
    exact hh.prodMk ((hr.mul continuous_const).prodMk (hr.mul continuous_const))

-- Proves continuity of each material point throughout gathering.
theorem gatherPanel_continuous (alpha : ℝ) (i : ℕ) (a b : ℝ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2) :
    Continuous (fun beta : ℝ => gatherPanel alpha beta i a b) := by
  have hv := gatherRay_continuous alpha i ha ha'
  have hw := gatherRay_continuous alpha (i+1) ha ha'
  unfold gatherPanel panelPoint
  exact ((continuous_const.mul hv.fst).add (continuous_const.mul hw.fst)).prodMk
    (((continuous_const.mul hv.snd.fst).add (continuous_const.mul hw.snd.fst)).prodMk
      ((continuous_const.mul hv.snd.snd).add (continuous_const.mul hw.snd.snd)))

-- Shows that neighboring panels remain joined along their common crease during
-- gathering.
theorem gatherPanel_glues (alpha beta : ℝ) (i : ℕ) (b : ℝ) :
    gatherPanel alpha beta i 0 b = gatherPanel alpha beta (i+1) b 0 := by
  exact panel_shared_ray _ _ _ _

-- Identifies the initial gathering ray with its flat-sheet position.
theorem gatherRay_start (alpha : ℝ) (i : ℕ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2) :
    gatherRay alpha 0 i = axialRay 1 0 ((i : ℝ)*alpha) := by
  have hd : 1+Real.sin alpha ≠ 0 := by
    have h := gather_den_positive alpha 0 ha ha'
    simp only [Real.cos_zero, one_mul] at h
    exact ne_of_gt h
  by_cases he : i % 2 = 0
  · simp [gatherRay, he]
  · simp [gatherRay, he, gatherRad, gatherAx, hd]

-- Identifies the initial gathering panel with the flat material sector.
theorem gatherPanel_start (alpha : ℝ) (i : ℕ) (a b : ℝ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2) :
    gatherPanel alpha 0 i a b =
      panelPoint (axialRay 1 0 ((i : ℝ)*alpha))
        (axialRay 1 0 (((i+1 : ℕ) : ℝ)*alpha)) a b := by
  unfold gatherPanel
  rw [gatherRay_start alpha i ha ha', gatherRay_start alpha (i+1) ha ha']

-- Shows that gathering rays repeat after a full cycle of 2n indices.
theorem gatherRay_period (n : ℕ) (hn : 3 ≤ n) (beta : ℝ) (i : ℕ) :
    gatherRay (accordionAlpha n) beta (i+2*n) = gatherRay (accordionAlpha n) beta i := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have h : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hang : ((i+2*n : ℕ) : ℝ)*accordionAlpha n =
      (i : ℝ)*accordionAlpha n+2*Real.pi := by
    unfold accordionAlpha
    push_cast
    field_simp [hn0] 
  by_cases he : i % 2 = 0
  · have he' : (i+2*n) % 2 = 0 := by omega
    simp only [gatherRay, he, he',
    axialRay, hang, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have he' : (i+2*n) % 2 ≠ 0 := by omega
    simp only [gatherRay, he, he', axialRay, hang, Real.cos_add_two_pi, Real.sin_add_two_pi]

-- Shows that the last and first panels remain joined during gathering.
theorem gatherPanel_seam (n : ℕ) (hn : 3 ≤ n) (beta b : ℝ) :
    gatherPanel (accordionAlpha n) beta (2*n-1) 0 b =
      gatherPanel (accordionAlpha n) beta 0 b 0 := by
  have hk : 2*n-1+1 = 0+2*n := by omega
  unfold gatherPanel
  rw [hk, gatherRay_period n hn beta 0]
  exact panel_shared_ray _ _ _ _


/-! ## 5. Stage two: closing the gathered fan -/

-- Gives the position of a bounding ray as the gathered fan closes.
noncomputable def closeRay (alpha t : ℝ) (i : ℕ) : SpacePoint :=
  if i % 2 = 0 then (1,0,0) else
    axialRay (Real.sin alpha) (Real.cos alpha) ((1-t)*(i : ℝ)*alpha)

-- Gives the spatial position of a material point during fan closing.
noncomputable def closePanel (alpha t : ℝ) (i : ℕ) (a b : ℝ) : SpacePoint :=
  panelPoint (closeRay alpha t i) (closeRay alpha t (i+1)) a b

-- Shows that the final gathering rays match the initial closing rays.
theorem gather_to_close (alpha : ℝ) (i : ℕ) :
    gatherRay alpha (Real.pi/2) i = closeRay alpha 0 i := by
  by_cases he : i % 2 = 0
  · simp [gatherRay, closeRay, he, axialRay, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · simp [gatherRay, closeRay, he, gatherRad, gatherAx, Real.cos_pi_div_two, Real.sin_pi_div_two]

-- Shows that the two folding stages agree at their transition.
theorem two_stages_join (alpha : ℝ) (i : ℕ) (a b : ℝ) :
    gatherPanel alpha (Real.pi/2) i a b = closePanel alpha 0 i a b := by
  unfold gatherPanel closePanel
  rw [gather_to_close, gather_to_close]

-- Proves that closing rays have unit length.
theorem closeRay_unit (alpha t : ℝ) (i : ℕ) :
    dot3 (closeRay alpha t i) (closeRay alpha t i) = 1 := by
  by_cases he : i % 2 = 0
  · norm_num [closeRay, he, dot3]
  · simp only [closeRay, ite_eq_right he]
    exact axial_unit _ _ _ (Real.sin_sq_add_cos_sq alpha)

-- Proves that adjacent closing rays retain their original angle.
theorem closeRay_adjacent (alpha t : ℝ) (i : ℕ) :
    dot3 (closeRay alpha t i) (closeRay alpha t (i+1)) = Real.cos alpha := by
  by_cases he : i % 2 = 0
  · have hn : (i+1) % 2 ≠ 0 := by omega
    simp [closeRay, he, hn, axialRay, dot3]
  · have hn : (i+1) % 2 = 0 := by omega
    simp [closeRay, he, hn, axialRay, dot3]

-- Proves that fan closing preserves distances within each rigid sector.
theorem closePanel_metric (alpha t : ℝ) (i : ℕ) (a b c d : ℝ) :
    spaceSqDist (closePanel alpha t i a b) (closePanel alpha t i c d) =
      panelMetric alpha a b c d := by
  unfold closePanel
  exact panel_distance _ _ _ _ _ _ _ (closeRay_unit alpha t i)
    (closeRay_unit alpha t (i+1)) (closeRay_adjacent alpha t i)

-- Proves continuity of the bounding rays during closing.
theorem closeRay_continuous (alpha : ℝ) (i : ℕ) :
    Continuous (fun t : ℝ => closeRay alpha t i) := by
  by_cases he : i % 2 = 0
  · simp only [closeRay, ite_eq_left he]
    exact continuous_const
  · simp only [closeRay, ite_eq_right he, axialRay]
    fun_prop

-- Proves continuity of each material point during closing.
theorem closePanel_continuous (alpha : ℝ) (i : ℕ) (a b : ℝ) :
    Continuous (fun t : ℝ => closePanel alpha t i a b) := by
  have hv := closeRay_continuous alpha i
  have hw := closeRay_continuous alpha (i+1)
  unfold closePanel panelPoint
  exact ((continuous_const.mul hv.fst).add (continuous_const.mul hw.fst)).prodMk
    (((continuous_const.mul hv.snd.fst).add (continuous_const.mul hw.snd.fst)).prodMk
      ((continuous_const.mul hv.snd.snd).add (continuous_const.mul hw.snd.snd)))

-- Shows that adjacent panels remain joined along their crease during closing.
theorem closePanel_glues (alpha t : ℝ) (i : ℕ) (b : ℝ) :
    closePanel alpha t i 0 b = closePanel alpha t (i+1) b 0 := by
  exact panel_shared_ray _ _ _ _

-- Shows that the first and last panels remain joined during closing.
theorem closePanel_seam (n : ℕ) (hn : 3 ≤ n) (alpha t b : ℝ) :
    closePanel alpha t (2*n-1) 0 b = closePanel alpha t 0 b 0 := by
  have h : (2*n-1+1) % 2 = 0 := by omega
  have hr : closeRay alpha t (2*n-1+1) = closeRay alpha t 0 := by
    simp [closeRay, h]
  unfold closePanel
  rw [hr]
  exact panel_shared_ray _ _ _ _

-- Shows that fan azimuths retain their strict index order before final closure.
theorem fan_azimuth_order (alpha t : ℝ) (i j : ℕ)
    (ha : 0 < alpha) (ht : t < 1) (hij : i < j) :
    (1-t)*(i : ℝ)*alpha < (1-t)*(j : ℝ)*alpha := by
  have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hij' (by linarith)) ha

-- Gives the final planar coordinates of a panel according to its parity.
theorem closePanel_final (alpha : ℝ) (i : ℕ) (a b : ℝ) :
    closePanel alpha 1 i a b =
      if i % 2 = 0 then (a+b*Real.cos alpha, b*Real.sin alpha, 0)
      else (b+a*Real.cos alpha, a*Real.sin alpha, 0) := by
  by_cases he : i % 2 = 0
  · have hn : (i+1) % 2 ≠ 0 := by omega
    simp [closePanel, closeRay, he, hn, panelPoint, axialRay]
  · have hn : (i+1) % 2 = 0 := by omega
    simp [closePanel, closeRay, he, hn, panelPoint, axialRay, add_comm]

-- Proves that every marked vertex aligns at the same axial point.
theorem collapse_vertices_align (alpha R : ℝ) (j : ℕ) :
    closePanel alpha 1 (2*j) R 0 = (R,0,0) ∧
    closePanel alpha 1 (2*j+1) 0 R = (R,0,0) := by
  have he : (2*j) % 2 = 0 := by omega
  have ho : (2*j+1) % 2 ≠ 0 := by omega
  constructor
  · rw [closePanel_final, ite_eq_left he]
    simp
  · rw [closePanel_final, ite_eq_right ho]
    simp


/-! ## 6. Separating sectors during the motion -/

-- Defines a signed coordinate relative to an azimuthal plane.
noncomputable def azimuthDet (phi : ℝ) (p : SpacePoint) : ℝ :=
  Real.cos phi*p.2.2-Real.sin phi*p.2.1

-- Expresses a panel point's signed coordinate using its material coefficients.
theorem panel_azimuth_det (phi r h s k u v a b : ℝ) :
    azimuthDet phi (panelPoint (axialRay r h u) (axialRay s k v) a b) =
      a*r*Real.sin (u-phi)+b*s*Real.sin (v-phi) := by
  rw [Real.sin_sub, Real.sin_sub]
  unfold azimuthDet panelPoint axialRay
  ring

-- Separates panel points lying on opposite sides of an azimuthal plane.
theorem panels_opposite_halfplanes (phi r h s k r' h' s' k' u v u' v' a b c d : ℝ)
    (hr : 0 < r) (hs : 0 < s) (hr' : 0 < r') (hs' : 0 < s')
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : Real.sin (u-phi) < 0) (hv : Real.sin (v-phi) ≤ 0)
    (hu' : 0 ≤ Real.sin (u'-phi)) (hv' : 0 ≤ Real.sin (v'-phi)) :
    panelPoint (axialRay r h u) (axialRay s k v) a b ≠
      panelPoint (axialRay r' h' u') (axialRay s' k' v') c d := by
  intro he
  have hdet := congrArg (azimuthDet phi) he
  rw [panel_azimuth_det, panel_azimuth_det] at hdet
  have hneg := mul_neg_of_pos_of_neg (mul_pos ha hr) hu
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb hs.le) hv
  have hnonneg1 := mul_nonneg (mul_nonneg hc hr'.le) hu'
  have hnonneg2 := mul_nonneg (mul_nonneg hd hs'.le) hv'
  linarith

-- Returns the transverse radius of a gathering ray.
noncomputable def gatherR (alpha beta : ℝ) (i : ℕ) : ℝ :=
  if i % 2 = 0 then Real.cos beta else gatherRad (Real.cos beta) (Real.sin alpha)

-- Returns the axial height of a gathering ray.
noncomputable def gatherH (alpha beta : ℝ) (i : ℕ) : ℝ :=
  if i % 2 = 0 then Real.sin beta else
    gatherAx (Real.cos beta) (Real.sin beta) (Real.cos alpha) (Real.sin alpha)

-- Expresses a gathering ray using its radial and axial components.
theorem gatherRay_as_axial (alpha beta : ℝ) (i : ℕ) :
    gatherRay alpha beta i =
      axialRay (gatherR alpha beta i) (gatherH alpha beta i) ((i : ℝ)*alpha) := by
  by_cases he : i % 2 = 0 <;> simp [gatherRay, gatherR, gatherH, he]

-- Shows that gathering rays have positive transverse radius before the fan forms.
theorem gatherR_positive (alpha beta : ℝ) (i : ℕ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2)
    (hb : 0 ≤ beta) (hb' : beta < Real.pi/2) : 0 < gatherR alpha beta i := by
  have hr : 0 < Real.cos beta :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb'⟩
  have hs : 0 < Real.sin alpha := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  by_cases he : i % 2 = 0
  · simpa only [gatherR, ite_eq_left he] using hr
  · simp only [gatherR, ite_eq_right he, gatherRad]
    exact div_pos (add_pos hr hs) (gather_den_positive alpha beta ha ha')

-- Separates points in ordered gathering sectors within a half-turn under the stated
-- coefficient conditions.
theorem gathering_interiors_near (alpha beta : ℝ) (i j : ℕ)
    (a b c d : ℝ) (ha : 0 < alpha) (ha' : alpha < Real.pi/2)
    (hb : 0 ≤ beta) (hb' : beta < Real.pi/2) (hij : i < j)
    (hnear : (j : ℝ)*alpha-(i : ℝ)*alpha ≤ Real.pi)
    (ha0 : 0 < a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) :
    gatherPanel alpha beta i a b ≠ gatherPanel alpha beta j c d := by
  let phi : ℝ := ((i+1 : ℕ) : ℝ)*alpha
  have hstart : (i : ℝ)*alpha-phi = -alpha := by
    dsimp [phi]
    push_cast
    ring
  have hnext : (j : ℝ)*alpha-phi ≥ 0 := by
    have hj : ((i+1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show i+1 ≤ j by omega)
    dsimp [phi]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hj ha.le)
  have hend : ((j+1 : ℕ) : ℝ)*alpha-phi = (j : ℝ)*alpha-(i : ℝ)*alpha := by
    dsimp [phi]
    push_cast
    ring
  have hmore : (j : ℝ)*alpha-phi ≤ ((j+1 : ℕ) : ℝ)*alpha-phi := by
    have hj : (j : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ j)
    linarith only [mul_le_mul_of_nonneg_right hj ha.le]
  have hneg : Real.sin ((i : ℝ)*alpha-phi) < 0 := by
    rw [hstart, Real.sin_neg]
    exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos]))
  have hzero : Real.sin (((i+1 : ℕ) : ℝ)*alpha-phi) ≤ 0 := by
    dsimp [phi]
    simp
  have hj0 := Real.sin_nonneg_of_nonneg_of_le_pi hnext (by linarith only [hmore,hend,hnear])
  have hj1 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hmore,hnext] :
      0 ≤ ((j+1 : ℕ) : ℝ)*alpha-phi) (by linarith only [hend,hnear])
  unfold gatherPanel
  simp only [gatherRay_as_axial]
  exact panels_opposite_halfplanes phi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (gatherR_positive alpha beta i ha ha' hb hb')
    (gatherR_positive alpha beta (i+1) ha ha' hb hb')
    (gatherR_positive alpha beta j ha ha' hb hb')
    (gatherR_positive alpha beta (j+1) ha ha' hb hb')
    ha0 hb0 hc0 hd0 hneg hzero hj0 hj1

-- Shows that gathering panel positions repeat after 2n sectors.
theorem gatherPanel_period (n : ℕ) (hn : 3 ≤ n) (beta : ℝ)
    (i : ℕ) (a b : ℝ) :
    gatherPanel (accordionAlpha n) beta (i+2*n) a b =
      gatherPanel (accordionAlpha n) beta i a b := by
  have h : i+2*n+1 = (i+1)+2*n := by omega
  unfold gatherPanel
  rw [h, gatherRay_period n hn beta i, gatherRay_period n hn beta (i+1)]

-- Shows that n sector angles sum to π.
theorem accordionAlpha_times_n (n : ℕ) (hn : 3 ≤ n) :
    (n : ℝ)*accordionAlpha n = Real.pi := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have h : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  unfold accordionAlpha
  field_simp [hn0]

-- Proves that interiors of distinct sectors do not meet before gathering finishes.
theorem gathering_distinct_interiors (n : ℕ) (hn : 3 ≤ n)
    (beta : ℝ) (hb : 0 ≤ beta) (hb' : beta < Real.pi/2)
    (i j : ℕ) (hij : i < j) (hj : j < 2*n)
    (a b c d : ℝ) (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d) :
    gatherPanel (accordionAlpha n) beta i a b ≠
      gatherPanel (accordionAlpha n) beta j c d := by
  obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
  have hturn := accordionAlpha_times_n n hn
  by_cases hnear : j ≤ i+n
  · have hcast : (j : ℝ) ≤ (i : ℝ)+(n : ℝ) := by exact_mod_cast hnear
    have hm := mul_le_mul_of_nonneg_right hcast ha.le
    have hbound : (j : ℝ)*accordionAlpha n-(i : ℝ)*accordionAlpha n ≤ Real.pi := by
      linarith only [hm,hturn]
    exact gathering_interiors_near _ beta i j a b c d ha ha' hb hb' hij hbound
      ha0 hb0.le hc0.le hd0.le
  · have hwrap : j < i+2*n := by omega
    have hcast : ((i+2*n : ℕ) : ℝ) ≤ (j : ℝ)+(n : ℝ) := by
      exact_mod_cast (show i+2*n ≤ j+n by omega)
    have hm := mul_le_mul_of_nonneg_right hcast ha.le
    have hbound : ((i+2*n : ℕ) : ℝ)*accordionAlpha n-(j : ℝ)*accordionAlpha n ≤ Real.pi := by
      linarith only [hm,hturn]
    have hsep := gathering_interiors_near _ beta j (i+2*n) c d a b ha ha' hb hb'
      hwrap hbound hc0 hd0.le ha0.le hb0.le
    rw [gatherPanel_period n hn beta i a b] at hsep
    exact Ne.symm hsep

-- Separates positive-radius polar points with distinct directions within one turn.
theorem positive_polar_directions_distinct (A B phi psi : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hlt : phi < psi) (hspan : psi-phi < 2*Real.pi) :
    (A*Real.cos phi, A*Real.sin phi) ≠ (B*Real.cos psi, B*Real.sin psi) := by
  intro he
  have hx := congrArg (fun p : PaperPoint => p.1) he
  have hy := congrArg (fun p : PaperPoint => p.2) he
  change A*Real.cos phi = B*Real.cos psi at hx
  change A*Real.sin phi = B*Real.sin psi at hy
  have hunitPhi := trig_unit phi
  have hunitPsi := trig_unit psi
  have hs : A^2 = B^2 := by
    calc
      A^2 = (A*Real.cos phi)^2+(A*Real.sin phi)^2 := by
        linear_combination -(A^2)*hunitPhi
      _ = (B*Real.cos psi)^2+(B*Real.sin psi)^2 := by rw [hx,hy]
      _ = B^2 := by linear_combination B^2*hunitPsi
  have hfact : (A-B)*(A+B)=0 := by nlinarith only [hs]
  have hab : A=B := by
    rcases mul_eq_zero.mp hfact with h | h
    · linarith
    · linarith
  rw [← hab] at hx hy
  have hc := mul_left_cancel₀ (ne_of_gt hA) hx
  have hs' := mul_left_cancel₀ (ne_of_gt hA) hy
  have hcos : Real.cos (phi-psi) = 1 := by
    rw [Real.cos_sub,hc,hs']
    nlinarith only [trig_unit psi]
  have hangle := (Real.cos_eq_one_iff_of_lt_of_lt
    (show -(2*Real.pi) < phi-psi by linarith)
    (show phi-psi < 2*Real.pi by linarith [Real.pi_pos])).mp hcos
  linarith

-- Places a material point in a gathered fan pair at a given azimuth.
noncomputable def fanPairPoint (alpha phi a b : ℝ) : SpacePoint :=
  panelPoint (1,0,0) (axialRay (Real.sin alpha) (Real.cos alpha) phi) a b

-- Proves that distinct closing fan pairs do not meet away from the common axis before
-- closure.
theorem closing_distinct_pairs (n : ℕ) (hn : 3 ≤ n) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (i j : ℕ) (hij : i < j) (hj : j < n)
    (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    fanPairPoint (accordionAlpha n) ((1-t)*((2*i+1 : ℕ) : ℝ)*accordionAlpha n) a b ≠
      fanPairPoint (accordionAlpha n) ((1-t)*((2*j+1 : ℕ) : ℝ)*accordionAlpha n) c d := by
  obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
  have hs : 0 < Real.sin (accordionAlpha n) :=
    Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hphi := fan_azimuth_order (accordionAlpha n) t (2*i+1) (2*j+1) ha ht1 (by omega)
  have hturn := accordionAlpha_times_n n hn
  have hi0 : 0 ≤ ((2*i+1 : ℕ) : ℝ) := by positivity
  have hjn : ((2*j+1 : ℕ) : ℝ) < 2*(n : ℝ) := by
    exact_mod_cast (show 2*j+1 < 2*n by omega)
  have hupper := mul_lt_mul_of_pos_right hjn ha
  have hj0 : 0 ≤ ((2*j+1 : ℕ) : ℝ)*accordionAlpha n := by positivity
  have hle := mul_le_mul_of_nonneg_right (show 1-t ≤ 1 by linarith) hj0
  have htpos : 0 ≤ 1-t := by linarith
  have hlower : 0 ≤ (1-t)*((2*i+1 : ℕ) : ℝ)*accordionAlpha n :=
    mul_nonneg (mul_nonneg htpos hi0) ha.le
  have hspan : (1-t)*((2*j+1 : ℕ) : ℝ)*accordionAlpha n-
      (1-t)*((2*i+1 : ℕ) : ℝ)*accordionAlpha n < 2*Real.pi := by
    linarith only [hupper,hturn,hle,hlower]
  intro he
  have hp := congrArg (fun p : SpacePoint => p.2) he
  apply positive_polar_directions_distinct (b*Real.sin (accordionAlpha n))
    (d*Real.sin (accordionAlpha n)) _ _ (mul_pos hb hs) (mul_pos hd hs) hphi hspan
  unfold fanPairPoint panelPoint axialRay at hp
  simpa only [mul_zero,zero_add,mul_assoc] using hp


/-! ## 7. Orientation of the final panels -/

-- Computes a fan point's squared transverse distance from the common axis.
theorem fan_axis_radius_squared (alpha phi a b : ℝ) :
    (fanPairPoint alpha phi a b).2.1^2 +
      (fanPairPoint alpha phi a b).2.2^2 = (b*Real.sin alpha)^2 := by
  have hunit := trig_unit phi
  calc
    _ = (b*Real.sin alpha)^2 * (Real.cos phi^2+Real.sin phi^2) := by
      unfold fanPairPoint panelPoint axialRay
      ring
    _ = _ := by rw [hunit, mul_one]

-- Shows that distinct fan pairs can meet only at equal points on the common axis before
-- closure.
theorem closing_contacts_only_axis (n : ℕ) (hn : 3 ≤ n)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (i j : ℕ) (hij : i < j) (hj : j < n)
    (a b c d : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : fanPairPoint (accordionAlpha n)
      ((1-t)*((2*i+1 : ℕ) : ℝ)*accordionAlpha n) a b =
      fanPairPoint (accordionAlpha n)
      ((1-t)*((2*j+1 : ℕ) : ℝ)*accordionAlpha n) c d) :
    b = 0 ∧ d = 0 ∧ a = c := by
  obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
  have hs := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hrad : (b*Real.sin (accordionAlpha n))^2 =
      (d*Real.sin (accordionAlpha n))^2 := by
    calc
      _ = _ := (fan_axis_radius_squared (accordionAlpha n)
        ((1-t)*((2*i+1 : ℕ) : ℝ)*accordionAlpha n) a b).symm
      _ = _ := congrArg (fun p : SpacePoint => p.2.1^2+p.2.2^2) h
      _ = _ := fan_axis_radius_squared (accordionAlpha n)
        ((1-t)*((2*j+1 : ℕ) : ℝ)*accordionAlpha n) c d
  have hb0 : b = 0 := by
    by_contra hbne
    have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hbne)
    have hdne : d ≠ 0 := by
      intro hd0
      rw [hd0] at hrad
      have hz : (b*Real.sin (accordionAlpha n))^2 = 0 := by simpa using hrad
      have hp : 0 < b*Real.sin (accordionAlpha n) := mul_pos hbpos hs
      exact (ne_of_gt (pow_pos hp 2)) hz
    have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hdne)
    exact closing_distinct_pairs n hn t ht0 ht1 i j hij hj a b c d hbpos hdpos h
  have hd0 : d = 0 := by
    rw [hb0] at hrad
    have hz : (d*Real.sin (accordionAlpha n))^2 = 0 := by simpa using hrad.symm
    have hprod : d*Real.sin (accordionAlpha n) = 0 := by
      by_contra hne
      exact (pow_ne_zero 2 hne) hz
    exact (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hs)
  have hx := congrArg (fun p : SpacePoint => p.1) h
  have hac : a = c := by
    simpa [fanPairPoint,panelPoint,axialRay,hb0,hd0] using hx
  exact ⟨hb0,hd0,hac⟩

-- Shows that the two panels of a pair approach their shared plane from opposite sides.
theorem gathering_pair_contact_sides (alpha beta : ℝ) (j : ℕ)
    (a b : ℝ) (ha : 0 < alpha) (ha' : alpha < Real.pi/2)
    (hb0 : 0 ≤ beta) (hb1 : beta < Real.pi/2) (ha0 : 0 < a) :
    azimuthDet (((2*j+1 : ℕ) : ℝ)*alpha)
        (gatherPanel alpha beta (2*j) a b) < 0 ∧
    0 < azimuthDet (((2*j+1 : ℕ) : ℝ)*alpha)
        (gatherPanel alpha beta (2*j+1) b a) := by
  let phi : ℝ := ((2*j+1 : ℕ) : ℝ)*alpha
  have hleft : ((2*j : ℕ) : ℝ)*alpha-phi = -alpha := by
    dsimp [phi]
    push_cast
    ring
  have hmid : ((2*j+1 : ℕ) : ℝ)*alpha-phi = 0 := by
    dsimp [phi]
    ring
  have hright : ((2*j+1+1 : ℕ) : ℝ)*alpha-phi = alpha := by
    dsimp [phi]
    push_cast
    ring
  have hs : 0 < Real.sin alpha :=
    Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hrl := gatherR_positive alpha beta (2*j) ha ha' hb0 hb1
  have hrr := gatherR_positive alpha beta (2*j+1+1) ha ha' hb0 hb1
  change azimuthDet phi (gatherPanel alpha beta (2*j) a b) < 0 ∧
    0 < azimuthDet phi (gatherPanel alpha beta (2*j+1) b a)
  constructor
  · simp only [gatherPanel, gatherRay_as_axial, panel_azimuth_det,
      hleft, hmid, Real.sin_neg, Real.sin_zero, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg (mul_pos ha0 hrl) (neg_neg_of_pos hs)
  · simp only [gatherPanel, gatherRay_as_axial, panel_azimuth_det,
      hmid, hright, Real.sin_zero, mul_zero, zero_add]
    exact mul_pos (mul_pos ha0 hrr) hs

-- Computes the signed azimuthal coordinate of a fan pair point.
theorem fan_signed_coordinate (alpha phi psi a b : ℝ) :
    azimuthDet phi (fanPairPoint alpha psi a b) =
      b*Real.sin alpha*Real.sin (psi-phi) := by
  rw [Real.sin_sub]
  unfold azimuthDet fanPairPoint panelPoint axialRay
  ring

-- Shows that a fan point lies on the positive side under the stated angular conditions.
theorem fan_contact_positive_side (alpha phi psi a b : ℝ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2)
    (hb : 0 < b) (hlo : phi < psi) (hhi : psi-phi < Real.pi) :
    0 < azimuthDet phi (fanPairPoint alpha psi a b) := by
  rw [fan_signed_coordinate]
  have hs := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hd := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlo) hhi
  exact mul_pos (mul_pos hb hs) hd

-- Shows that later fan pairs approach earlier pairs from the positive side in late
-- closing.
theorem closing_pair_contact_sides (n : ℕ) (hn : 3 ≤ n)
    (t : ℝ) (ht0 : 1/2 ≤ t) (ht1 : t < 1)
    (i j : ℕ) (hij : i < j) (hj : j < n)
    (a b : ℝ) (hb : 0 < b) :
    0 < azimuthDet ((1-t)*((2*i+1 : ℕ) : ℝ)*accordionAlpha n)
      (fanPairPoint (accordionAlpha n)
        ((1-t)*((2*j+1 : ℕ) : ℝ)*accordionAlpha n) a b) := by
  obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
  have hturn := accordionAlpha_times_n n hn
  have horder := fan_azimuth_order (accordionAlpha n) t (2*i+1) (2*j+1)
    ha ht1 (by omega)
  have hjn : ((2*j+1 : ℕ) : ℝ) < 2*(n : ℝ) := by
    exact_mod_cast (show 2*j+1 < 2*n by omega)
  have hbase : ((2*j+1 : ℕ) : ℝ)*accordionAlpha n < 2*Real.pi := by
    have hm := mul_lt_mul_of_pos_right hjn ha
    linarith only [hm,hturn]
  have hfac : 0 < 1-t := by linarith
  have hmul := mul_lt_mul_of_pos_left hbase hfac
  have hupper : (1-t)*((2*j+1 : ℕ) : ℝ)*accordionAlpha n < Real.pi := by
    have hp := mul_le_mul_of_nonneg_right (show 1-t ≤ 1/2 by linarith)
      (show 0 ≤ 2*Real.pi by positivity)
    linarith only [hmul,hp]
  have hlower : 0 ≤ (1-t)*((2*i+1 : ℕ) : ℝ)*accordionAlpha n :=
    mul_nonneg (mul_nonneg hfac.le (by positivity)) ha.le
  exact fan_contact_positive_side _ _ _ a b ha ha' hb horder
    (by linarith only [hupper,hlower])

-- Collects the signed approach conditions supporting the intended final layer order.
def LayerArrivalCertificate (n : ℕ) : Prop :=
  (∀ beta : ℝ, 0 ≤ beta → beta < Real.pi/2 → ∀ (j : ℕ) (a b : ℝ), 0 < a →
    azimuthDet (((2*j+1 : ℕ) : ℝ)*accordionAlpha n)
        (gatherPanel (accordionAlpha n) beta (2*j) a b) < 0 ∧
    0 < azimuthDet (((2*j+1 : ℕ) : ℝ)*accordionAlpha n)
        (gatherPanel (accordionAlpha n) beta (2*j+1) b a)) ∧
  (∀ t : ℝ, 1/2 ≤ t → t < 1 → ∀ i j : ℕ, i < j → j < n → ∀ a b : ℝ, 0 < b →
    0 < azimuthDet ((1-t)*((2*i+1 : ℕ) : ℝ)*accordionAlpha n)
      (fanPairPoint (accordionAlpha n)
        ((1-t)*((2*j+1 : ℕ) : ℝ)*accordionAlpha n) a b))

-- Establishes the arrival-side certificate for the explicit folding motion.
theorem layer_arrival_certified (n : ℕ) (hn : 3 ≤ n) :
    LayerArrivalCertificate n := by
  obtain ⟨ha, ha'⟩ := accordionAlpha_bounds n hn
  unfold LayerArrivalCertificate
  constructor
  · intro beta hb0 hb1 j a b ha0
    exact gathering_pair_contact_sides _ beta j a b ha ha' hb0 hb1 ha0
  · intro t ht0 ht1 i j hij hj a b hb
    exact closing_pair_contact_sides n hn t ht0 ht1 i j hij hj a b hb

-- Defines the final normal's signed component perpendicular to the folded plane.
noncomputable def finalNormalZ (alpha : ℝ) (i : ℕ) : ℝ :=
  (closeRay alpha 1 i).1 * (closeRay alpha 1 (i+1)).2.1 -
  (closeRay alpha 1 i).2.1 * (closeRay alpha 1 (i+1)).1

-- Computes the normal component for even-indexed panels.
theorem final_normal_even (alpha : ℝ) (j : ℕ) :
    finalNormalZ alpha (2*j) = Real.sin alpha := by
  have he : (2*j) % 2 = 0 := by omega
  simp [finalNormalZ, closeRay, he, axialRay]

-- Computes the normal component for odd-indexed panels.
theorem final_normal_odd (alpha : ℝ) (j : ℕ) :
    finalNormalZ alpha (2*j+1) = -Real.sin alpha := by
  have he : (2*j+1+1) % 2 = 0 := by omega
  simp [finalNormalZ, closeRay, he, axialRay]

-- Establishes opposite normal signs for the two panels at a midpoint gap.
theorem midpoint_gap_front (alpha : ℝ) (j : ℕ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2) :
    0 < finalNormalZ alpha (2*j) ∧ finalNormalZ alpha (2*j+1) < 0 := by
  rw [final_normal_even, final_normal_odd]
  have hs := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  exact ⟨hs, neg_neg_of_pos hs⟩


/-! ## 8. A single punch with 2n distinct material preimages

R is the circumradius and u in (0,1) sets how close the punch is to the
vertex creases. The punch is modelled as a point. -/

-- Defines the material coordinates of the punch preimage in each sector.
noncomputable def punchCoefficients (alpha R u : ℝ) (i : ℕ) : ℝ × ℝ :=
  if i % 2 = 0 then ((1-u)*R, u*R*Real.cos alpha)
  else (u*R*Real.cos alpha, (1-u)*R)

-- Locates a punched material point in the original flat sheet.
noncomputable def materialHole (alpha R u : ℝ) (i : ℕ) : SpacePoint :=
  gatherPanel alpha 0 i (punchCoefficients alpha R u i).1
    (punchCoefficients alpha R u i).2

-- Locates the same material point in the final folded stack.
noncomputable def foldedHole (alpha R u : ℝ) (i : ℕ) : SpacePoint :=
  closePanel alpha 1 i (punchCoefficients alpha R u i).1
    (punchCoefficients alpha R u i).2

-- Defines the shared spatial point at which the folded stack is punched.
noncomputable def commonPunch (alpha R u : ℝ) : SpacePoint :=
  ((1-u)*R + (u*R*Real.cos alpha)*Real.cos alpha,
    (u*R*Real.cos alpha)*Real.sin alpha, 0)

-- Shows that the punch preimages lie strictly inside their sectors for R > 0 and 0 < u
-- < 1.
theorem punch_coefficients_positive (alpha R u : ℝ) (i : ℕ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2)
    (hR : 0 < R) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < (punchCoefficients alpha R u i).1 ∧
    0 < (punchCoefficients alpha R u i).2 := by
  have hc : 0 < Real.cos alpha :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ha'⟩
  have hA : 0 < (1-u)*R := mul_pos (by linarith) hR
  have hB : 0 < u*R*Real.cos alpha := mul_pos (mul_pos hu0 hR) hc
  by_cases he : i % 2 = 0
  · simpa [punchCoefficients,he] using And.intro hA hB
  · simpa [punchCoefficients,he] using And.intro hB hA

-- Proves that all sector punch preimages map to the common punch point.
theorem all_punch_holes_align (alpha R u : ℝ) (i : ℕ) :
    foldedHole alpha R u i = commonPunch alpha R u := by
  by_cases he : i % 2 = 0
  · simp [foldedHole,punchCoefficients,closePanel_final,commonPunch,he]
  · simp [foldedHole,punchCoefficients,closePanel_final,commonPunch,he]

-- Expresses the first punch preimage on a polygon edge as an affine combination of its
-- endpoints.
theorem hole_on_first_half_edge (alpha phi R u : ℝ) :
    panelPoint (axialRay 1 0 (phi-alpha)) (axialRay 1 0 phi)
      ((1-u)*R) (u*R*Real.cos alpha) =
    panelPoint (axialRay R 0 (phi-alpha)) (axialRay R 0 (phi+alpha))
      (1-u/2) (u/2) := by
  apply Prod.ext
  · simp [panelPoint,axialRay]
  · apply Prod.ext
    · simp [panelPoint,axialRay,Real.cos_sub,Real.cos_add]
      <;> ring
    · simp [panelPoint,axialRay,Real.sin_sub,Real.sin_add]
      <;> ring

-- Expresses the second punch preimage on a polygon edge as an affine combination of its
-- endpoints.
theorem hole_on_second_half_edge (alpha phi R u : ℝ) :
    panelPoint (axialRay 1 0 phi) (axialRay 1 0 (phi+alpha))
      (u*R*Real.cos alpha) ((1-u)*R) =
    panelPoint (axialRay R 0 (phi-alpha)) (axialRay R 0 (phi+alpha))
      (u/2) (1-u/2) := by
  apply Prod.ext
  · simp [panelPoint,axialRay]
  · apply Prod.ext
    · simp [panelPoint,axialRay,Real.cos_sub,Real.cos_add]
      <;> ring
    · simp [panelPoint,axialRay,Real.sin_sub,Real.sin_add]
      <;> ring

-- Identifies the two material holes on each polygon edge at offsets u/2 and 1-u/2.
theorem material_holes_on_polygon_edge (alpha R u : ℝ) (j : ℕ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2) :
    let phi := ((2*j+1 : ℕ) : ℝ)*alpha
    let v := axialRay R 0 (phi-alpha)
    let w := axialRay R 0 (phi+alpha)
    materialHole alpha R u (2*j) = panelPoint v w (1-u/2) (u/2) ∧
    materialHole alpha R u (2*j+1) = panelPoint v w (u/2) (1-u/2) := by
  dsimp only
  have he : (2*j) % 2 = 0 := by omega
  have ho : (2*j+1) % 2 ≠ 0 := by omega
  have hleft : ((2*j : ℕ) : ℝ)*alpha = ((2*j+1 : ℕ) : ℝ)*alpha-alpha := by
    push_cast
    ring
  have hright : ((2*j+1+1 : ℕ) : ℝ)*alpha = ((2*j+1 : ℕ) : ℝ)*alpha+alpha := by
    push_cast
    ring
  constructor
  · simp only [materialHole,punchCoefficients,ite_eq_left he]
    rw [gatherPanel_start _ _ _ _ ha ha', hleft]
    exact hole_on_first_half_edge alpha _ R u
  · simp only [materialHole,punchCoefficients,ite_eq_right ho]
    rw [gatherPanel_start _ _ _ _ ha ha', hright]
    exact hole_on_second_half_edge alpha _ R u

-- Proves that different valid sectors contribute distinct material holes.
theorem material_holes_distinct (n : ℕ) (hn : 3 ≤ n) (R u : ℝ)
    (hR : 0 < R) (hu0 : 0 < u) (hu1 : u < 1)
    (i j : ℕ) (hij : i < j) (hj : j < 2*n) :
    materialHole (accordionAlpha n) R u i ≠ materialHole (accordionAlpha n) R u j := by
  obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
  obtain ⟨hiA,hiB⟩ := punch_coefficients_positive _ R u i ha ha' hR hu0 hu1
  obtain ⟨hjA,hjB⟩ := punch_coefficients_positive _ R u j ha ha' hR hu0 hu1
  unfold materialHole
  exact gathering_distinct_interiors n hn 0 (by norm_num) (by positivity)
    i j hij hj _ _ _ _ hiA hiB hjA hjB

-- Proves injectivity of the material-hole map on the 2n sector indices.
theorem material_holes_index_injective (n : ℕ) (hn : 3 ≤ n) (R u : ℝ)
    (hR : 0 < R) (hu0 : 0 < u) (hu1 : u < 1) :
    Function.Injective (fun i : Fin (2*n) => materialHole (accordionAlpha n) R u i.val) := by
  intro i j he
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact material_holes_distinct n hn R u hR hu0 hu1 i.val j.val h j.isLt he
  · exact material_holes_distinct n hn R u hR hu0 hu1 j.val i.val h i.isLt he.symm

-- Collects the material holes into a finite set.
noncomputable def materialHoleSet (n : ℕ) (R u : ℝ) : Finset SpacePoint := by
  classical
  exact Finset.univ.image (fun i : Fin (2*n) => materialHole (accordionAlpha n) R u i.val)

-- Proves that the single point punch has 2n distinct material holes.
theorem material_hole_count (n : ℕ) (hn : 3 ≤ n) (R u : ℝ)
    (hR : 0 < R) (hu0 : 0 < u) (hu1 : u < 1) :
    (materialHoleSet n R u).card = 2*n := by
  classical
  unfold materialHoleSet
  rw [Finset.card_image_of_injective _ (material_holes_index_injective n hn R u hR hu0 hu1)] <;> simp


/-! ## 9. Global contact checks -/

-- Shows that nonnegative numbers with equal squares are equal.
theorem nonnegative_eq_of_sq_eq (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^2 = y^2) : x = y := by
  have hp : (x-y)*(x+y) = 0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hp with h1 | h2 <;> linarith

-- Shows that zero material distance implies equality of both coefficients.
theorem panelMetric_zero_coefficients (alpha a b c d : ℝ)
    (hs : 0 < Real.sin alpha) (h : panelMetric alpha a b c d = 0) :
    a = c ∧ b = d := by
  have hid : panelMetric alpha a b c d =
      (a-c+(b-d)*Real.cos alpha)^2 + ((b-d)*Real.sin alpha)^2 := by
    unfold panelMetric
    linear_combination -((b-d)^2) * (trig_unit alpha)
  rw [hid] at h
  have hz : ((b-d)*Real.sin alpha)^2 = 0 := by
    nlinarith only [h, sq_nonneg (a-c+(b-d)*Real.cos alpha),
      sq_nonneg ((b-d)*Real.sin alpha)]
  have hp : (b-d)*Real.sin alpha = 0 := by
    by_contra hn
    exact (pow_ne_zero 2 hn) hz
  have hbd : b = d := sub_eq_zero.mp
    ((mul_eq_zero.mp hp).resolve_right (ne_of_gt hs))
  rw [hbd] at h
  have hac : (a-c)^2 = 0 := by simpa using h
  have hz' : a-c = 0 := by
    by_contra hn
    exact (pow_ne_zero 2 hn) hac
  exact ⟨sub_eq_zero.mp hz', hbd⟩

-- Shows that coincident gathering points in one sector have equal material coordinates.
theorem gathering_same_sector_coefficients (alpha beta : ℝ) (i : ℕ)
    (a b c d : ℝ) (ha : 0 < alpha) (ha' : alpha < Real.pi/2)
    (h : gatherPanel alpha beta i a b = gatherPanel alpha beta i c d) :
    a = c ∧ b = d := by
  have hm := gatherPanel_metric alpha beta i a b c d ha ha'
  rw [h] at hm
  have hz : panelMetric alpha a b c d = 0 := by
    simpa [spaceSqDist] using hm.symm
  exact panelMetric_zero_coefficients _ _ _ _ _
    (Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])) hz

-- Expresses a gathering point's signed coordinate in terms of its bounding rays.
theorem gathering_signed_coordinate (alpha beta phi : ℝ) (i : ℕ)
    (a b : ℝ) :
    azimuthDet phi (gatherPanel alpha beta i a b) =
      a*gatherR alpha beta i*Real.sin ((i : ℝ)*alpha-phi) +
      b*gatherR alpha beta (i+1)*Real.sin (((i+1 : ℕ) : ℝ)*alpha-phi) := by
  simp only [gatherPanel, gatherRay_as_axial, panel_azimuth_det]

-- Restricts contacts between nearby ordered sectors to their facing boundary rays.
theorem gathering_near_contact_coefficients (alpha beta : ℝ) (i j : ℕ)
    (a b c d : ℝ) (ha : 0 < alpha) (ha' : alpha < Real.pi/2)
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta < Real.pi/2)
    (hij : i < j) (hnear : (j : ℝ)*alpha-(i : ℝ)*alpha ≤ Real.pi)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (h : gatherPanel alpha beta i a b = gatherPanel alpha beta j c d) :
    a = 0 ∧ d = 0 := by
  have haz : a = 0 := by
    by_contra hne
    exact gathering_interiors_near alpha beta i j a b c d ha ha'
      hbeta0 hbeta1 hij hnear (lt_of_le_of_ne ha0 (Ne.symm hne))
      hb0 hc0 hd0 h
  have hi'' : ((i+1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show i+1 ≤ j by omega)
  have hie := mul_le_mul_of_nonneg_right hi'' ha.le
  have hstep : (i : ℝ)*alpha ≤ ((i+1 : ℕ) : ℝ)*alpha :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ i)) ha.le
  have hs1 : Real.sin (((i+1 : ℕ) : ℝ)*alpha-(j : ℝ)*alpha) ≤ 0 := by
    have hx : 0 ≤ -(((i+1 : ℕ) : ℝ)*alpha-(j : ℝ)*alpha) := by linarith only [hie]
    have hy : -(((i+1 : ℕ) : ℝ)*alpha-(j : ℝ)*alpha) ≤ Real.pi := by
      linarith only [hnear,hstep]
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx hy
    rw [Real.sin_neg] at hs
    linarith only [hs]
  have hjend : ((j+1 : ℕ) : ℝ)*alpha-(j : ℝ)*alpha = alpha := by
    push_cast
    ring
  have hsin : 0 < Real.sin alpha :=
    Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hr1 := gatherR_positive alpha beta (i+1) ha ha' hbeta0 hbeta1
  have hr2 := gatherR_positive alpha beta (j+1) ha ha' hbeta0 hbeta1
  have hdet := congrArg (azimuthDet ((j : ℝ)*alpha)) h
  rw [gathering_signed_coordinate, gathering_signed_coordinate, haz,
    hjend, sub_self, Real.sin_zero] at hdet
  simp only [zero_mul, mul_zero, zero_add] at hdet
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb0 hr1.le) hs1
  have hdz : d = 0 := by
    by_contra hne
    have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hne)
    have hp := mul_pos (mul_pos hdpos hr2) hsin
    linarith only [hdet, hnonpos, hp]
  exact ⟨haz, hdz⟩

-- Shows that contacts between nearby gathering sectors already coincide on the flat
-- sheet.
theorem gathering_near_no_new_contacts (alpha beta : ℝ) (i j : ℕ)
    (a b c d : ℝ) (ha : 0 < alpha) (ha' : alpha < Real.pi/2)
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta < Real.pi/2)
    (hij : i < j) (hnear : (j : ℝ)*alpha-(i : ℝ)*alpha ≤ Real.pi)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (h : gatherPanel alpha beta i a b = gatherPanel alpha beta j c d) :
    gatherPanel alpha 0 i a b = gatherPanel alpha 0 j c d := by
  obtain ⟨haz, hdz⟩ := gathering_near_contact_coefficients alpha beta i j a b c d
    ha ha' hbeta0 hbeta1 hij hnear ha0 hb0 hc0 hd0 h
  subst a
  subst d
  have hzi : gatherPanel alpha beta i 0 0 = (0,0,0) := by
    simp [gatherPanel, panelPoint]
  have hzj : gatherPanel alpha beta j 0 0 = (0,0,0) := by
    simp [gatherPanel, panelPoint]
  have hi := gatherPanel_metric alpha beta i 0 b 0 0 ha ha'
  have hj := gatherPanel_metric alpha beta j c 0 0 0 ha ha'
  rw [hzi, h] at hi
  rw [hzj] at hj
  have hsq : b^2 = c^2 := by
    simpa [panelMetric] using hi.symm.trans hj
  have hbc := nonnegative_eq_of_sq_eq b c hb0 hc0 hsq
  subst c
  by_cases hzero : b = 0
  · subst b
    simp [gatherPanel, panelPoint]
  · have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hzero)
    by_cases hadj : i+1 = j
    · subst j
      exact gatherPanel_glues alpha 0 i b
    · exfalso
      have hltN : i+1 < j := by omega
      have hltR : ((i+1 : ℕ) : ℝ) < (j : ℝ) := by exact_mod_cast hltN
      have hlt := mul_lt_mul_of_pos_right hltR ha
      have hstep : (i : ℝ)*alpha ≤ ((i+1 : ℕ) : ℝ)*alpha :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ i)) ha.le
      have hspan : (j : ℝ)*alpha-((i+1 : ℕ) : ℝ)*alpha < 2*Real.pi := by
        linarith only [hnear,hstep,Real.pi_pos]
      have hdiff := positive_polar_directions_distinct
        (b*gatherR alpha beta (i+1)) (b*gatherR alpha beta j)
        (((i+1 : ℕ) : ℝ)*alpha) ((j : ℝ)*alpha)
        (mul_pos hbpos (gatherR_positive _ _ _ ha ha' hbeta0 hbeta1))
        (mul_pos hbpos (gatherR_positive _ _ _ ha ha' hbeta0 hbeta1)) hlt hspan
      have hp := congrArg (fun p : SpacePoint => p.2) h
      apply hdiff
      simpa only [gatherPanel,gatherRay_as_axial,panelPoint,axialRay,
        zero_mul,zero_add,add_zero,mul_assoc] using hp

-- Extends the gathering contact result to all ordered sectors, including wraparound.
theorem gathering_ordered_no_new_contacts (n : ℕ) (hn : 3 ≤ n)
    (beta : ℝ) (hbeta0 : 0 ≤ beta) (hbeta1 : beta < Real.pi/2)
    (i j : ℕ) (hij : i < j) (hj : j < 2*n)
    (a b c d : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (h : gatherPanel (accordionAlpha n) beta i a b =
      gatherPanel (accordionAlpha n) beta j c d) :
    gatherPanel (accordionAlpha n) 0 i a b = gatherPanel (accordionAlpha n) 0 j c d := by
  obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
  have hturn := accordionAlpha_times_n n hn
  by_cases hnear : j ≤ i+n
  · have hcast : (j : ℝ) ≤ (i : ℝ)+(n : ℝ) := by exact_mod_cast hnear
    have hm := mul_le_mul_of_nonneg_right hcast ha.le
    have hbound : (j : ℝ)*accordionAlpha n-(i : ℝ)*accordionAlpha n ≤ Real.pi := by
      linarith only [hm,hturn]
    exact gathering_near_no_new_contacts _ beta i j a b c d ha ha' hbeta0 hbeta1
      hij hbound ha0 hb0 hc0 hd0 h
  · have hwrap : j < i+2*n := by omega
    have hcast : ((i+2*n : ℕ) : ℝ) ≤ (j : ℝ)+(n : ℝ) := by
      exact_mod_cast (show i+2*n ≤ j+n by omega)
    have hm := mul_le_mul_of_nonneg_right hcast ha.le
    have hbound : ((i+2*n : ℕ) : ℝ)*accordionAlpha n-(j : ℝ)*accordionAlpha n ≤ Real.pi := by
      linarith only [hm,hturn]
    have he : gatherPanel (accordionAlpha n) beta j c d =
        gatherPanel (accordionAlpha n) beta (i+2*n) a b := by
      rw [gatherPanel_period n hn beta i a b]
      exact h.symm
    have hr := gathering_near_no_new_contacts _ beta j (i+2*n) c d a b
      ha ha' hbeta0 hbeta1 hwrap hbound hc0 hd0 ha0 hb0 he
    rw [gatherPanel_period n hn 0 i a b] at hr
    exact hr.symm

-- Proves that no new material-point coincidences occur before gathering finishes.
theorem gathering_no_new_contacts (n : ℕ) (hn : 3 ≤ n)
    (beta : ℝ) (hbeta0 : 0 ≤ beta) (hbeta1 : beta < Real.pi/2)
    (i j : Fin (2*n)) (a b c d : ℝ)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (h : gatherPanel (accordionAlpha n) beta i.val a b =
      gatherPanel (accordionAlpha n) beta j.val c d) :
    gatherPanel (accordionAlpha n) 0 i.val a b =
      gatherPanel (accordionAlpha n) 0 j.val c d := by
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact gathering_ordered_no_new_contacts n hn beta hbeta0 hbeta1 i.val j.val
      hij j.isLt a b c d ha0 hb0 hc0 hd0 h
  · have he : i = j := Fin.ext hij
    subst j
    obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
    obtain ⟨hac,hbd⟩ := gathering_same_sector_coefficients _ beta i.val a b c d ha ha' h
    rw [hac,hbd]
  · exact (gathering_ordered_no_new_contacts n hn beta hbeta0 hbeta1 j.val i.val
      hij i.isLt c d a b hc0 hd0 ha0 hb0 h.symm).symm

-- Gives the spatial position of a gathered fan pair during closing.
noncomputable def closingPair (n : ℕ) (t : ℝ) (j : ℕ)
    (a b : ℝ) : SpacePoint :=
  fanPairPoint (accordionAlpha n)
    ((1-t)*((2*j+1 : ℕ) : ℝ)*accordionAlpha n) a b

-- Shows that coincident closing-pair points have equal material coefficients.
theorem closingPair_coefficients (n : ℕ) (hn : 3 ≤ n)
    (t : ℝ) (i j : ℕ) (a b c d : ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : closingPair n t i a b = closingPair n t j c d) :
    a = c ∧ b = d := by
  obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
  have hs : 0 < Real.sin (accordionAlpha n) :=
    Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hr := congrArg (fun p : SpacePoint => p.2.1^2+p.2.2^2) h
  unfold closingPair at hr
  rw [fan_axis_radius_squared, fan_axis_radius_squared] at hr
  have hprod : b*Real.sin (accordionAlpha n) = d*Real.sin (accordionAlpha n) :=
    nonnegative_eq_of_sq_eq _ _ (mul_nonneg hb hs.le) (mul_nonneg hd hs.le) hr
  have hp : (b-d)*Real.sin (accordionAlpha n) = 0 := by
    rw [sub_mul, hprod, sub_self]
  have hbd : b = d := sub_eq_zero.mp
    ((mul_eq_zero.mp hp).resolve_right (ne_of_gt hs))
  have hx := congrArg (fun p : SpacePoint => p.1) h
  have hx' : a+b*Real.cos (accordionAlpha n) =
      c+d*Real.cos (accordionAlpha n) := by
    simpa [closingPair,fanPairPoint,panelPoint,axialRay] using hx
  rw [hbd] at hx'
  exact ⟨by linarith only [hx'], hbd⟩

-- Characterizes closing contacts by equal coefficients and a shared pair, axis or final
-- closure.
theorem closingPair_contact_iff (n : ℕ) (hn : 3 ≤ n)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (i j : Fin n) (a b c d : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    closingPair n t i.val a b = closingPair n t j.val c d ↔
      a = c ∧ b = d ∧ (i = j ∨ b = 0 ∨ t = 1) := by
  constructor
  · intro h
    obtain ⟨hac,hbd⟩ := closingPair_coefficients n hn t i.val j.val a b c d hb hd h
    refine ⟨hac,hbd,?_⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · by_cases ht : t = 1
      · exact Or.inr (Or.inr ht)
      · have ht' : t < 1 := lt_of_le_of_ne ht1 ht
        have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hcontact := closing_contacts_only_axis n hn t ht0 ht'
            i.val j.val hlt j.isLt a b c d hb hd h
          exact Or.inr (Or.inl hcontact.1)
        · have hcontact := closing_contacts_only_axis n hn t ht0 ht'
            j.val i.val hlt i.isLt c d a b hd hb h.symm
          exact Or.inr (Or.inl hcontact.2.1)
  · rintro ⟨hac,hbd,hcases⟩
    rcases hcases with hij | hbzero | ht
    · rw [hac,hbd,hij]
    · have hdzero : d = 0 := hbd.symm.trans hbzero
      rw [hac,hbzero,hdzero]
      simp [closingPair,fanPairPoint,panelPoint,axialRay]
    · rw [hac,hbd,ht]
      simp [closingPair,fanPairPoint,panelPoint,axialRay]


/-! ## 10. Exact punch preimages and the folded-state theorem -/

-- Proves that each final panel has unique material coordinates for a given point.
theorem final_panel_coefficients_unique (alpha : ℝ) (i : ℕ)
    (a b c d : ℝ) (hs : 0 < Real.sin alpha)
    (h : closePanel alpha 1 i a b = closePanel alpha 1 i c d) :
    a = c ∧ b = d := by
  have hm := closePanel_metric alpha 1 i a b c d
  rw [h] at hm
  have hz : panelMetric alpha a b c d = 0 := by
    simpa [spaceSqDist] using hm.symm
  exact panelMetric_zero_coefficients _ _ _ _ _ hs hz

-- Characterizes the unique material coordinates mapping to the common punch in each
-- panel.
theorem punch_preimage_iff (n : ℕ) (hn : 3 ≤ n) (R u : ℝ)
    (i : ℕ) (a b : ℝ) :
    closePanel (accordionAlpha n) 1 i a b = commonPunch (accordionAlpha n) R u ↔
      a = (punchCoefficients (accordionAlpha n) R u i).1 ∧
      b = (punchCoefficients (accordionAlpha n) R u i).2 := by
  constructor
  · intro h
    obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
    have hs := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
    have hchosen := all_punch_holes_align (accordionAlpha n) R u i
    change closePanel (accordionAlpha n) 1 i
      (punchCoefficients (accordionAlpha n) R u i).1
      (punchCoefficients (accordionAlpha n) R u i).2 = _ at hchosen
    exact final_panel_coefficients_unique _ i _ _ _ _ hs (h.trans hchosen.symm)
  · rintro ⟨ha,hb⟩
    rw [ha,hb]
    exact all_punch_holes_align (accordionAlpha n) R u i

-- Combines rigidity, continuity, contact, alignment and punch-count results for the
-- explicit motion.
theorem final_radial_geometric_theorem (n : ℕ) (hn : 3 ≤ n) (R u : ℝ)
    (hR : 0 < R) (hu0 : 0 < u) (hu1 : u < 1) :
    (materialHoleSet n R u).card = 2*n ∧
    (∀ i : Fin (2*n), ∀ a b : ℝ,
      closePanel (accordionAlpha n) 1 i.val a b = commonPunch (accordionAlpha n) R u ↔
        a = (punchCoefficients (accordionAlpha n) R u i.val).1 ∧
        b = (punchCoefficients (accordionAlpha n) R u i.val).2) ∧
    (∀ j : ℕ, j < n →
      closePanel (accordionAlpha n) 1 (2*j) R 0 = (R,0,0)) ∧
    (∀ i a b, Continuous (fun beta : ℝ => gatherPanel (accordionAlpha n) beta i a b)) ∧
    (∀ i a b, Continuous (fun t : ℝ => closePanel (accordionAlpha n) t i a b)) ∧
    (∀ i a b, gatherPanel (accordionAlpha n) (Real.pi/2) i a b =
      closePanel (accordionAlpha n) 0 i a b) ∧
    (∀ beta i a b c d, spaceSqDist
      (gatherPanel (accordionAlpha n) beta i a b)
      (gatherPanel (accordionAlpha n) beta i c d) =
        panelMetric (accordionAlpha n) a b c d) ∧
    (∀ t i a b c d, spaceSqDist
      (closePanel (accordionAlpha n) t i a b)
      (closePanel (accordionAlpha n) t i c d) =
        panelMetric (accordionAlpha n) a b c d) ∧
    (∀ beta i b, gatherPanel (accordionAlpha n) beta i 0 b =
      gatherPanel (accordionAlpha n) beta (i+1) b 0) ∧
    (∀ t i b, closePanel (accordionAlpha n) t i 0 b =
      closePanel (accordionAlpha n) t (i+1) b 0) ∧
    (∀ beta b, gatherPanel (accordionAlpha n) beta (2*n-1) 0 b =
      gatherPanel (accordionAlpha n) beta 0 b 0) ∧
    (∀ t b, closePanel (accordionAlpha n) t (2*n-1) 0 b =
      closePanel (accordionAlpha n) t 0 b 0) ∧
    (∀ i j : Fin (2*n), ¬ Interleaves (lowerLayer i.val) (upperLayer n i.val)
      (lowerLayer j.val) (upperLayer n j.val)) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ i j : Fin n, ∀ a b c d : ℝ,
      0 ≤ b → 0 ≤ d →
      (closingPair n t i.val a b = closingPair n t j.val c d ↔
        a = c ∧ b = d ∧ (i = j ∨ b = 0 ∨ t = 1))) ∧
    (∀ beta : ℝ, 0 ≤ beta → beta < Real.pi/2 →
      ∀ i j : Fin (2*n), ∀ a b c d : ℝ,
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      gatherPanel (accordionAlpha n) beta i.val a b =
        gatherPanel (accordionAlpha n) beta j.val c d →
      gatherPanel (accordionAlpha n) 0 i.val a b =
        gatherPanel (accordionAlpha n) 0 j.val c d) := by
  obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
  refine ⟨material_hole_count n hn R u hR hu0 hu1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a b
    exact punch_preimage_iff n hn R u i.val a b
  · intro j _
    exact (collapse_vertices_align (accordionAlpha n) R j).1
  · intro i a b
    exact gatherPanel_continuous _ i a b ha ha'
  · intro i a b
    exact closePanel_continuous _ i a b
  · intro i a b
    exact two_stages_join _ i a b
  · intro beta i a b c d
    exact gatherPanel_metric _ beta i a b c d ha ha'
  · intro t i a b c d
    exact closePanel_metric _ t i a b c d
  · intro beta i b
    exact gatherPanel_glues _ beta i b
  · intro t i b
    exact closePanel_glues _ t i b
  · intro beta b
    exact gatherPanel_seam n hn beta b
  · intro t b
    exact closePanel_seam n hn _ t b
  · intro i j
    exact stack_connections_do_not_interleave n i.val j.val i.isLt j.isLt
  · intro t ht0 ht1 i j a b c d hb hd
    exact closingPair_contact_iff n hn t ht0 ht1 i j a b c d hb hd
  · intro beta h0 h1 i j a b c d ha hb hc hd he
    exact gathering_no_new_contacts n hn beta h0 h1 i j a b c d ha hb hc hd he


/-! ## 11. The marked regular polygon -/

-- Defines linear interpolation between two planar points.
noncomputable def lerp (p q : PaperPoint) (s : ℝ) : PaperPoint :=
  ((1-s)*p.1 + s*q.1, (1-s)*p.2 + s*q.2)

-- Defines vertex k of a regular n-gon with circumradius R.
noncomputable def polyVertex (n : ℕ) (R : ℝ) (k : ℕ) : PaperPoint :=
  polarPoint R (2*(k : ℝ)*accordionAlpha n)

-- Defines the squared side length of the regular polygon.
noncomputable def sideSq (n : ℕ) (R : ℝ) : ℝ :=
  2*R^2*(1 - Real.cos (2*accordionAlpha n))

-- Identifies points on the union of the polygon's closed edges.
abbrev OnBoundary (n : ℕ) (R : ℝ) (y : PaperPoint) : Prop :=
  ∃ j : ℕ, j < n ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    y = lerp (polyVertex n R j) (polyVertex n R (j+1)) t

-- Proves symmetry of squared planar distance.
theorem paperSqDist_comm (p q : PaperPoint) :
    paperSqDist p q = paperSqDist q p := by
  unfold paperSqDist
  ring

-- Shows that a planar point has zero distance from itself.
theorem paperSqDist_self (p : PaperPoint) : paperSqDist p p = 0 := by
  unfold paperSqDist
  ring

-- Shows that interpolation at parameter one gives the second endpoint.
theorem lerp_one (p q : PaperPoint) : lerp p q 1 = q := by
  simp [lerp]

-- Combines nested planar interpolations into one affine parameter.
theorem lerp_lerp (p q : PaperPoint) (a b s : ℝ) :
    lerp (lerp p q a) (lerp p q b) s = lerp p q ((1-s)*a + s*b) := by
  simp only [lerp, Prod.mk.injEq]
  constructor <;> ring

-- Computes the squared distance between two points on the same interpolated line.
theorem lerp_sqDist (p q : PaperPoint) (a b : ℝ) :
    paperSqDist (lerp p q a) (lerp p q b) = (a-b)^2 * paperSqDist p q := by
  simp only [paperSqDist, lerp]
  ring

-- Proves that adjacent polygon vertices have the prescribed squared side length.
theorem polyVertex_side (n : ℕ) (R : ℝ) (j : ℕ) :
    paperSqDist (polyVertex n R j) (polyVertex n R (j+1)) = sideSq n R := by
  have e : 2*(j : ℝ)*accordionAlpha n - 2*((j+1 : ℕ) : ℝ)*accordionAlpha n =
      -(2*accordionAlpha n) := by
    push_cast
    ring
  unfold polyVertex
  rw [polar_sqdist, e, Real.cos_neg]
  unfold sideSq
  ring

-- Gives the same side-length identity with endpoints reversed.
theorem polyVertex_side' (n : ℕ) (R : ℝ) (j : ℕ) :
    paperSqDist (polyVertex n R (j+1)) (polyVertex n R j) = sideSq n R := by
  rw [paperSqDist_comm]
  exact polyVertex_side n R j

-- Shows that vertex indices repeat after n steps.
theorem polyVertex_period (n : ℕ) (hn : 3 ≤ n) (R : ℝ) (k : ℕ) :
    polyVertex n R (n+k) = polyVertex n R k := by
  have hturn := accordionAlpha_times_n n hn
  have e : 2*((n+k : ℕ) : ℝ)*accordionAlpha n =
      2*(k : ℝ)*accordionAlpha n + 2*Real.pi := by
    push_cast
    linear_combination 2*hturn
  unfold polyVertex polarPoint
  rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi]

-- Bounds the squared side length between zero and four times the squared circumradius.
theorem sideSq_bounds (n : ℕ) (R : ℝ) :
    0 ≤ sideSq n R ∧ sideSq n R ≤ 4*R^2 := by
  have hc1 := Real.cos_le_one (2*accordionAlpha n)
  have hc2 := Real.neg_one_le_cos (2*accordionAlpha n)
  have hR := sq_nonneg R
  unfold sideSq
  constructor
  · exact mul_nonneg (by positivity) (by linarith)
  · nlinarith


/-! ## 12. The 2n creases -/

-- Defines the unit direction of a radial crease.
noncomputable def creaseUnit (n k : ℕ) : PaperPoint :=
  polarPoint 1 ((k : ℝ)*accordionAlpha n)

-- Identifies points lying on the nonnegative radial crease ray.
abbrev OnCrease (n k : ℕ) (p : PaperPoint) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ p = polarPoint r ((k : ℝ)*accordionAlpha n)

-- Proves that different valid crease indices have different directions.
theorem creaseUnit_distinct (n : ℕ) (hn : 3 ≤ n) (i j : ℕ)
    (hij : i < j) (hj : j < 2*n) :
    creaseUnit n i ≠ creaseUnit n j := by
  obtain ⟨ha, _⟩ := accordionAlpha_bounds n hn
  have hturn := accordionAlpha_times_n n hn
  have hijR : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  have hlt : (i : ℝ)*accordionAlpha n < (j : ℝ)*accordionAlpha n :=
    mul_lt_mul_of_pos_right hijR ha
  have hjr : (j : ℝ) < 2*(n : ℝ) := by exact_mod_cast hj
  have hupper := mul_lt_mul_of_pos_right hjr ha
  have hi0 : 0 ≤ (i : ℝ)*accordionAlpha n := mul_nonneg (Nat.cast_nonneg i) ha.le
  exact positive_polar_directions_distinct 1 1 _ _ one_pos one_pos hlt
    (by linarith)

-- Proves injectivity of the crease-direction map on the 2n indices.
theorem creaseUnit_injective (n : ℕ) (hn : 3 ≤ n) :
    Function.Injective (fun k : Fin (2*n) => creaseUnit n k.val) := by
  intro i j he
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact creaseUnit_distinct n hn i.val j.val h j.isLt he
  · exact creaseUnit_distinct n hn j.val i.val h i.isLt he.symm

-- Collects all radial crease directions into a finite set.
noncomputable def creaseSet (n : ℕ) : Finset PaperPoint := by
  classical
  exact Finset.univ.image (fun k : Fin (2*n) => creaseUnit n k.val)

-- Proves that the crease pattern contains exactly 2n distinct rays.
theorem crease_count (n : ℕ) (hn : 3 ≤ n) : (creaseSet n).card = 2*n := by
  classical
  unfold creaseSet
  rw [Finset.card_image_of_injective _ (creaseUnit_injective n hn)] <;> simp

-- Shows that each marked polygon vertex lies on its even-indexed crease.
theorem vertex_on_crease (n : ℕ) (R : ℝ) (hR : 0 < R) (j : ℕ) :
    OnCrease n (2*j) (polyVertex n R j) := by
  refine ⟨R, hR.le, ?_⟩
  unfold polyVertex
  rw [show ((2*j : ℕ) : ℝ) = 2*(j : ℝ) by norm_cast]

-- Shows that each edge midpoint lies on its odd-indexed crease.
theorem edge_midpoint_on_crease (n : ℕ) (hn : 3 ≤ n) (R : ℝ) (hR : 0 < R)
    (j : ℕ) :
    OnCrease n (2*j+1) (lerp (polyVertex n R j) (polyVertex n R (j+1)) (1/2)) := by
  obtain ⟨ha, ha'⟩ := accordionAlpha_bounds n hn
  have hc : 0 < Real.cos (accordionAlpha n) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha'⟩
  refine ⟨R*Real.cos (accordionAlpha n), (mul_pos hR hc).le, ?_⟩
  have e1 : 2*(j : ℝ)*accordionAlpha n =
      ((2*j+1 : ℕ) : ℝ)*accordionAlpha n - accordionAlpha n := by
    push_cast
    ring
  have e2 : 2*((j+1 : ℕ) : ℝ)*accordionAlpha n =
      ((2*j+1 : ℕ) : ℝ)*accordionAlpha n + accordionAlpha n := by
    push_cast
    ring
  unfold polyVertex
  rw [e1, e2]
  simp only [lerp, polarPoint, Prod.mk.injEq, Real.cos_sub, Real.cos_add,
    Real.sin_sub, Real.sin_add]
  constructor <;> ring

-- Shows that the sum of n equal alternating sector angles is π.
theorem kawasaki_alternating (n : ℕ) (hn : 3 ≤ n) :
    ∑ _j ∈ Finset.range n, accordionAlpha n = Real.pi := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact accordionAlpha_times_n n hn


/-! ## 13. The string through the punched holes -/

-- Defines the two string holes on each polygon edge using the punch offset.
noncomputable def stringHole (n : ℕ) (R u : ℝ) (k : ℕ) : PaperPoint :=
  lerp (polyVertex n R (k/2)) (polyVertex n R (k/2+1))
    (if k % 2 = 0 then u/2 else 1-u/2)

-- Identifies the first string hole on an edge at parameter u/2.
theorem stringHole_even (n : ℕ) (R u : ℝ) (j : ℕ) :
    stringHole n R u (2*j) =
      lerp (polyVertex n R j) (polyVertex n R (j+1)) (u/2) := by
  have hd : 2*j/2 = j := by omega
  have hm : 2*j % 2 = 0 := by omega
  unfold stringHole
  rw [hd, ite_eq_left hm]

-- Identifies the second string hole on an edge at parameter 1-u/2.
theorem stringHole_odd (n : ℕ) (R u : ℝ) (j : ℕ) :
    stringHole n R u (2*j+1) =
      lerp (polyVertex n R j) (polyVertex n R (j+1)) (1-u/2) := by
  have hd : (2*j+1)/2 = j := by omega
  have hm : ¬ (2*j+1) % 2 = 0 := by omega
  unfold stringHole
  rw [hd, ite_eq_right hm]

-- Embeds a planar material point into the original spatial sheet plane.
def toSheet (p : PaperPoint) : SpacePoint := (0, p.1, p.2)

-- Relates planar interpolation to its spatial panel representation.
theorem panel_toSheet (p q : PaperPoint) (a s : ℝ) (h : a = 1-s) :
    panelPoint (toSheet p) (toSheet q) a s = toSheet (lerp p q s) := by
  subst h
  simp only [panelPoint, toSheet, lerp, mul_zero, add_zero]

-- Proves that each unfolded punch preimage equals the corresponding string hole.
theorem materialHole_is_stringHole (n : ℕ) (hn : 3 ≤ n) (R u : ℝ) (k : ℕ) :
    materialHole (accordionAlpha n) R u k = toSheet (stringHole n R u k) := by
  obtain ⟨ha, ha'⟩ := accordionAlpha_bounds n hn
  have e1 : ∀ j : ℕ, ((2*j+1 : ℕ) : ℝ)*accordionAlpha n - accordionAlpha n =
      2*(j : ℝ)*accordionAlpha n := by
    intro j
    push_cast
    ring
  have e2 : ∀ j : ℕ, ((2*j+1 : ℕ) : ℝ)*accordionAlpha n + accordionAlpha n =
      2*((j+1 : ℕ) : ℝ)*accordionAlpha n := by
    intro j
    push_cast
    ring
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · obtain ⟨h1, _⟩ := material_holes_on_polygon_edge (accordionAlpha n) R u j ha ha'
    rw [h1, e1 j, e2 j, stringHole_even]
    exact panel_toSheet (polyVertex n R j) (polyVertex n R (j+1)) _ _ rfl
  · obtain ⟨_, h2⟩ := material_holes_on_polygon_edge (accordionAlpha n) R u j ha ha'
    rw [h2, e1 j, e2 j, stringHole_odd]
    exact panel_toSheet (polyVertex n R j) (polyVertex n R (j+1)) _ _ (by ring)

-- Defines the closed polygonal string route through cyclically consecutive holes.
abbrev OnString (n : ℕ) (R u : ℝ) (x : PaperPoint) : Prop :=
  ∃ k : ℕ, k < 2*n ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
    x = lerp (stringHole n R u k) (stringHole n R u ((k+1) % (2*n))) s

-- Identifies the hole following an even-indexed hole on the same polygon edge.
theorem next_after_even (n : ℕ) (R u : ℝ) (j : ℕ) (hj : 2*j < 2*n) :
    stringHole n R u ((2*j+1) % (2*n)) =
      lerp (polyVertex n R j) (polyVertex n R (j+1)) (1-u/2) := by
  rw [Nat.mod_eq_of_lt (show 2*j+1 < 2*n by omega)]
  exact stringHole_odd n R u j

-- Identifies the hole following an odd-indexed hole on the next edge, including
-- wraparound.
theorem next_after_odd (n : ℕ) (hn : 3 ≤ n) (R u : ℝ) (j : ℕ)
    (hj : 2*j+1 < 2*n) :
    stringHole n R u ((2*j+1+1) % (2*n)) =
      lerp (polyVertex n R (j+1)) (polyVertex n R (j+1+1)) (u/2) := by
  by_cases hlast : j+1 = n
  · have hk : 2*j+1+1 = 2*n := by omega
    have h0 := stringHole_even n R u 0
    simp only [Nat.mul_zero, Nat.zero_add] at h0
    have hv0 : polyVertex n R n = polyVertex n R 0 := by
      simpa using polyVertex_period n hn R 0
    rw [hk, Nat.mod_self, h0, hlast, polyVertex_period n hn R 1, hv0]
  · have hk : 2*j+1+1 < 2*n := by omega
    rw [Nat.mod_eq_of_lt hk, show 2*j+1+1 = 2*(j+1) by omega]
    exact stringHole_even n R u (j+1)


/-! ## 14. The string approximates the boundary of P -/

-- Shows that interpolation between the two hole parameters stays within the polygon
-- edge.
theorem edge_param_bounds (u s : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ (1-s)*(u/2) + s*(1-u/2) ∧ (1-s)*(u/2) + s*(1-u/2) ≤ 1 := by
  have h1s : 0 ≤ 1-s := by linarith
  have h1u : 0 ≤ 1-u := by linarith
  constructor
  · nlinarith [mul_nonneg h1s hu0.le, mul_nonneg hs0 h1u]
  · nlinarith [mul_nonneg h1s h1u]

-- Bounds squared distance for a convex combination of two vectors.
theorem convex_sq_bound (x1 x2 y1 y2 s D : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hx : x1^2 + x2^2 ≤ D) (hy : y1^2 + y2^2 ≤ D) :
    ((1-s)*x1 + s*y1)^2 + ((1-s)*x2 + s*y2)^2 ≤ D := by
  have hid : ((1-s)*x1 + s*y1)^2 + ((1-s)*x2 + s*y2)^2 =
      (1-s)*(x1^2+x2^2) + s*(y1^2+y2^2) -
        s*(1-s)*((x1-y1)^2+(x2-y2)^2) := by
    ring
  have h1s : 0 ≤ 1-s := by linarith
  have hgap : 0 ≤ s*(1-s)*((x1-y1)^2+(x2-y2)^2) :=
    mul_nonneg (mul_nonneg hs0 h1s) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hxD := mul_le_mul_of_nonneg_left hx h1s
  have hyD := mul_le_mul_of_nonneg_left hy hs0
  rw [hid]
  nlinarith [hxD, hyD, hgap]

-- Bounds the distance of a corner string segment from the associated vertex.
theorem corner_sq_bound (p v q : PaperPoint) (c s D : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : paperSqDist p v ≤ D) (hq : paperSqDist q v ≤ D) :
    paperSqDist (lerp (lerp p v (1-c)) (lerp v q c) s) v ≤ c^2 * D := by
  have hid : paperSqDist (lerp (lerp p v (1-c)) (lerp v q c) s) v =
      c^2 * (((1-s)*(p.1-v.1) + s*(q.1-v.1))^2 +
        ((1-s)*(p.2-v.2) + s*(q.2-v.2))^2) := by
    simp only [paperSqDist, lerp]
    ring
  rw [hid]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
  refine convex_sq_bound _ _ _ _ s D hs0 hs1 ?_ ?_
  · simpa only [paperSqDist] using hp
  · simpa only [paperSqDist] using hq

-- Proves that every point on the modeled string lies within the stated squared error of
-- the boundary.
theorem string_near_boundary (n : ℕ) (hn : 3 ≤ n) (R u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (x : PaperPoint) (hx : OnString n R u x) :
    ∃ y, OnBoundary n R y ∧ paperSqDist x y ≤ (u/2)^2 * sideSq n R := by
  obtain ⟨k, hk, s, hs0, hs1, rfl⟩ := hx
  have hS := (sideSq_bounds n R).1
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · -- Segment 2j runs along edge j, so it is part of ∂P.
    rw [stringHole_even, next_after_even n R u j hk, lerp_lerp]
    obtain ⟨hp0, hp1⟩ := edge_param_bounds u s hu0 hu1 hs0 hs1
    refine ⟨lerp (polyVertex n R j) (polyVertex n R (j+1))
        ((1-s)*(u/2) + s*(1-u/2)),
      ⟨j, by omega, (1-s)*(u/2) + s*(1-u/2), hp0, hp1, rfl⟩, ?_⟩
    rw [paperSqDist_self]
    exact mul_nonneg (sq_nonneg _) hS
  · -- Segment 2j+1 cuts the corner at vertex j+1.
    rw [stringHole_odd, next_after_odd n hn R u j hk]
    refine ⟨polyVertex n R (j+1),
      ⟨j, by omega, 1, zero_le_one, le_rfl, (lerp_one _ _).symm⟩, ?_⟩
    exact corner_sq_bound (polyVertex n R j) (polyVertex n R (j+1))
      (polyVertex n R (j+1+1)) (u/2) s (sideSq n R) hs0 hs1
      (le_of_eq (polyVertex_side n R j)) (le_of_eq (polyVertex_side' n R (j+1)))

-- Proves that every boundary point lies within the stated squared error of the modeled
-- string.
theorem boundary_near_string (n : ℕ) (R u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (y : PaperPoint) (hy : OnBoundary n R y) :
    ∃ x, OnString n R u x ∧ paperSqDist y x ≤ (u/2)^2 * sideSq n R := by
  obtain ⟨j, hj, t, ht0, ht1, rfl⟩ := hy
  have hS := (sideSq_bounds n R).1
  have hk : 2*j < 2*n := by omega
  have hseg : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      OnString n R u (lerp (polyVertex n R j) (polyVertex n R (j+1))
        ((1-s)*(u/2) + s*(1-u/2))) := by
    intro s hs0 hs1
    refine ⟨2*j, hk, s, hs0, hs1, ?_⟩
    rw [stringHole_even, next_after_even n R u j hk, lerp_lerp]
  by_cases hlo : t ≤ u/2
  · -- Between vertex j and the first hole: hole 2j is close enough.
    refine ⟨_, hseg 0 le_rfl zero_le_one, ?_⟩
    rw [lerp_sqDist, polyVertex_side]
    refine mul_le_mul_of_nonneg_right ?_ hS
    nlinarith [mul_nonneg ht0 (show 0 ≤ u - t by linarith)]
  · by_cases hhi : 1-u/2 ≤ t
    · -- Between the second hole and vertex j+1: hole 2j+1.
      refine ⟨_, hseg 1 zero_le_one le_rfl, ?_⟩
      rw [lerp_sqDist, polyVertex_side]
      refine mul_le_mul_of_nonneg_right ?_ hS
      nlinarith [mul_nonneg (show 0 ≤ 1 - t by linarith)
        (show 0 ≤ t - 1 + u by linarith)]
    · -- Between the two holes: the point is on the string itself.
      rw [not_le] at hlo hhi
      have h1u : 0 < 1-u := by linarith
      refine ⟨_, hseg ((t-u/2)/(1-u)) ?_ ?_, ?_⟩
      · exact div_nonneg (by linarith) h1u.le
      · rw [div_le_one h1u]
        linarith
      · have hs : (t-u/2)/(1-u)*(1-u) = t-u/2 := div_mul_cancel₀ (t-u/2) h1u.ne'
        have he : (1-(t-u/2)/(1-u))*(u/2) + (t-u/2)/(1-u)*(1-u/2) = t := by
          linear_combination hs
        rw [he, paperSqDist_self]
        exact mul_nonneg (sq_nonneg _) hS

-- Constructs a positive punch offset below one for any positive squared tolerance.
theorem exists_punch_offset (R ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ u * R^2 ≤ ε := by
  have hD : 0 < ε + R^2 + 1 := by linarith [sq_nonneg R]
  refine ⟨ε/(ε + R^2 + 1), div_pos hε hD, ?_, ?_⟩
  · rw [div_lt_one hD]
    linarith [sq_nonneg R]
  · rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    nlinarith [sq_nonneg R, mul_pos hε hε]

-- Shows that the chosen offset condition bounds the squared approximation error by ε.
theorem error_le_eps (n : ℕ) (R u ε : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (huR : u * R^2 ≤ ε) :
    (u/2)^2 * sideSq n R ≤ ε := by
  obtain ⟨_, hS⟩ := sideSq_bounds n R
  have hu2 : u^2 ≤ u := by nlinarith
  calc (u/2)^2 * sideSq n R ≤ (u/2)^2 * (4*R^2) :=
        mul_le_mul_of_nonneg_left hS (sq_nonneg _)
    _ = u^2 * R^2 := by ring
    _ ≤ u * R^2 := mul_le_mul_of_nonneg_right hu2 (sq_nonneg R)
    _ ≤ ε := huR


/-! ## 15. Which face each string segment lies on -/

-- Assigns a string segment to the front or back according to the final panel normal.
noncomputable def segmentFace (alpha : ℝ) (k : ℕ) : ℤ :=
  if 0 < finalNormalZ alpha k then 1 else -1

-- Shows that edge-following string segments lie on the front face.
theorem segmentFace_edge (alpha : ℝ) (j : ℕ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2) :
    segmentFace alpha (2*j) = 1 := by
  have h : 0 < finalNormalZ alpha (2*j) := (midpoint_gap_front alpha j ha ha').1
  unfold segmentFace
  exact ite_eq_left h

-- Shows that corner-connecting string segments lie on the back face.
theorem segmentFace_corner (alpha : ℝ) (j : ℕ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2) :
    segmentFace alpha (2*j+1) = -1 := by
  have h : ¬ 0 < finalNormalZ alpha (2*j+1) :=
    not_lt.mpr (midpoint_gap_front alpha j ha ha').2.le
  unfold segmentFace
  exact ite_eq_right h

-- Proves that every point of a front edge segment lies on the polygon boundary.
theorem front_segment_on_edge (n : ℕ) (R u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (j : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hj : j < n) :
    OnBoundary n R (lerp (stringHole n R u (2*j)) (stringHole n R u (2*j+1)) s) := by
  rw [stringHole_even, stringHole_odd, lerp_lerp]
  obtain ⟨hp0, hp1⟩ := edge_param_bounds u s hu0 hu1 hs0 hs1
  exact ⟨j, hj, (1-s)*(u/2) + s*(1-u/2), hp0, hp1, rfl⟩


/-! ## 16. Theorem 3 -/

-- Collects the explicit motion's geometric properties and exact punch-preimage results.
def FoldedStateCertificate (n : ℕ) (R u : ℝ) : Prop :=
    (materialHoleSet n R u).card = 2*n ∧
    (∀ i : Fin (2*n), ∀ a b : ℝ,
      closePanel (accordionAlpha n) 1 i.val a b = commonPunch (accordionAlpha n) R u ↔
        a = (punchCoefficients (accordionAlpha n) R u i.val).1 ∧
        b = (punchCoefficients (accordionAlpha n) R u i.val).2) ∧
    (∀ j : ℕ, j < n →
      closePanel (accordionAlpha n) 1 (2*j) R 0 = (R,0,0)) ∧
    (∀ i a b, Continuous (fun beta : ℝ => gatherPanel (accordionAlpha n) beta i a b)) ∧
    (∀ i a b, Continuous (fun t : ℝ => closePanel (accordionAlpha n) t i a b)) ∧
    (∀ i a b, gatherPanel (accordionAlpha n) (Real.pi/2) i a b =
      closePanel (accordionAlpha n) 0 i a b) ∧
    (∀ beta i a b c d, spaceSqDist
      (gatherPanel (accordionAlpha n) beta i a b)
      (gatherPanel (accordionAlpha n) beta i c d) =
        panelMetric (accordionAlpha n) a b c d) ∧
    (∀ t i a b c d, spaceSqDist
      (closePanel (accordionAlpha n) t i a b)
      (closePanel (accordionAlpha n) t i c d) =
        panelMetric (accordionAlpha n) a b c d) ∧
    (∀ beta i b, gatherPanel (accordionAlpha n) beta i 0 b =
      gatherPanel (accordionAlpha n) beta (i+1) b 0) ∧
    (∀ t i b, closePanel (accordionAlpha n) t i 0 b =
      closePanel (accordionAlpha n) t (i+1) b 0) ∧
    (∀ beta b, gatherPanel (accordionAlpha n) beta (2*n-1) 0 b =
      gatherPanel (accordionAlpha n) beta 0 b 0) ∧
    (∀ t b, closePanel (accordionAlpha n) t (2*n-1) 0 b =
      closePanel (accordionAlpha n) t 0 b 0) ∧
    (∀ i j : Fin (2*n), ¬ Interleaves (lowerLayer i.val) (upperLayer n i.val)
      (lowerLayer j.val) (upperLayer n j.val)) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ i j : Fin n, ∀ a b c d : ℝ,
      0 ≤ b → 0 ≤ d →
      (closingPair n t i.val a b = closingPair n t j.val c d ↔
        a = c ∧ b = d ∧ (i = j ∨ b = 0 ∨ t = 1))) ∧
    (∀ beta : ℝ, 0 ≤ beta → beta < Real.pi/2 →
      ∀ i j : Fin (2*n), ∀ a b c d : ℝ,
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      gatherPanel (accordionAlpha n) beta i.val a b =
        gatherPanel (accordionAlpha n) beta j.val c d →
      gatherPanel (accordionAlpha n) 0 i.val a b =
        gatherPanel (accordionAlpha n) 0 j.val c d)

-- Proves the two-sided squared-distance bound (u/2)^2 times the squared side length.
theorem string_approximation_error (n : ℕ) (hn : 3 ≤ n) (R u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) :
    (∀ x, OnString n R u x →
      ∃ y, OnBoundary n R y ∧ paperSqDist x y ≤ (u/2)^2 * sideSq n R) ∧
    (∀ y, OnBoundary n R y →
      ∃ x, OnString n R u x ∧ paperSqDist y x ≤ (u/2)^2 * sideSq n R) :=
  ⟨fun x hx => string_near_boundary n hn R u hu0 hu1 x hx,
   fun y hy => boundary_near_string n R u hu0 hu1 y hy⟩

-- Establishes the 2n-crease construction, punch alignment, string faces and arbitrary
-- approximation accuracy in the idealized model.
theorem theorem3_hole_punch_string (n : ℕ) (hn : 3 ≤ n) (R : ℝ) (hR : 0 < R)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      -- (1) 2n creases
      (creaseSet n).card = 2*n ∧
      (∀ j : ℕ, OnCrease n (2*j) (polyVertex n R j)) ∧
      (∀ j : ℕ, OnCrease n (2*j+1)
        (lerp (polyVertex n R j) (polyVertex n R (j+1)) (1/2))) ∧
      -- (2) the folded state
      FoldedStateCertificate n R u ∧
      -- (2') the order in which layers arrive in the stack
      LayerArrivalCertificate n ∧
      -- (3) the punched holes are the string holes
      (∀ k : ℕ, materialHole (accordionAlpha n) R u k = toSheet (stringHole n R u k)) ∧
      -- (4) the string approximates ∂P
      (∀ x, OnString n R u x → ∃ y, OnBoundary n R y ∧ paperSqDist x y ≤ ε) ∧
      (∀ y, OnBoundary n R y → ∃ x, OnString n R u x ∧ paperSqDist y x ≤ ε) ∧
      -- (5) faces
      (∀ j : ℕ, segmentFace (accordionAlpha n) (2*j) = 1 ∧
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 → j < n →
          OnBoundary n R (lerp (stringHole n R u (2*j)) (stringHole n R u (2*j+1)) s)) ∧
      (∀ j : ℕ, segmentFace (accordionAlpha n) (2*j+1) = -1) := by
  obtain ⟨ha, ha'⟩ := accordionAlpha_bounds n hn
  obtain ⟨u, hu0, hu1, huR⟩ := exists_punch_offset R ε hε
  have herr := error_le_eps n R u ε hu0 hu1 huR
  refine ⟨u, hu0, hu1, crease_count n hn, ?_, ?_, ?_,
    layer_arrival_certified n hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact vertex_on_crease n R hR j
  · intro j
    exact edge_midpoint_on_crease n hn R hR j
  · exact final_radial_geometric_theorem n hn R u hR hu0 hu1
  · intro k
    exact materialHole_is_stringHole n hn R u k
  · intro x hx
    obtain ⟨y, hy, hd⟩ := string_near_boundary n hn R u hu0 hu1 x hx
    exact ⟨y, hy, le_trans hd herr⟩
  · intro y hy
    obtain ⟨x, hx, hd⟩ := boundary_near_string n R u hu0 hu1 y hy
    exact ⟨x, hx, le_trans hd herr⟩
  · intro j
    refine ⟨segmentFace_edge _ j ha ha', ?_⟩
    intro s hs0 hs1 hj
    exact front_segment_on_edge n R u hu0 hu1 j s hs0 hs1 hj
  · intro j
    exact segmentFace_corner _ j ha ha'

-- Axiom dependencies of the principal results in this section.
#print axioms theorem3_hole_punch_string

end SequentialRadialFolding

/-! ## 17. Crease types, layer arrival and ordered threading

The final crease labels follow from the signed arrival order and panel
normals. Threading uses an ideal slack string and a cyclic successor;
the last connection represents tying the ends after unfolding.
-/

namespace SequentialRadialFolding

-- Defines the two possible crease labels, mountain and valley.
inductive CreaseKind where
  | mountain
  | valley
  deriving DecidableEq, Repr

-- Assigns valleys to the closing seam and odd rays, and mountains to the remaining even
-- rays.
def creaseKind (k : ℕ) : CreaseKind :=
  if k = 0 ∨ k % 2 = 1 then .valley else .mountain

-- Collects the ordinary even crease indices labeled mountain.
def mountainIndices (n : ℕ) : Finset ℕ :=
  (Finset.range (n-1)).image (fun j => 2*(j+1))

-- Collects the odd crease indices and closing seam labeled valley.
def valleyIndices (n : ℕ) : Finset ℕ :=
  insert 0 ((Finset.range n).image (fun j => 2*j+1))

-- Characterizes mountain-index membership by the crease label and index range.
theorem mountain_mem_iff (n k : ℕ) :
    k ∈ mountainIndices n ↔ k < 2*n ∧ creaseKind k = .mountain := by
  simp only [mountainIndices, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have h : ¬ (2*(j+1) = 0 ∨ 2*(j+1) % 2 = 1) := by omega
    exact ⟨by omega, by simp [creaseKind]⟩
  · rintro ⟨hk,hkind⟩
    have h : ¬ (k = 0 ∨ k % 2 = 1) := by
      intro h
      simp [creaseKind,h] at hkind
    refine ⟨k/2-1, ?_, ?_⟩ <;> omega

-- Characterizes valley-index membership by the crease label and index range.
theorem valley_mem_iff (n : ℕ) (hn : 3 ≤ n) (k : ℕ) :
    k ∈ valleyIndices n ↔ k < 2*n ∧ creaseKind k = .valley := by
  simp only [valleyIndices, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (rfl | ⟨j,hj,rfl⟩)
    · exact ⟨by omega, by simp [creaseKind]⟩
    · have h : 2*j+1 = 0 ∨ (2*j+1)%2 = 1 := by omega
      exact ⟨by omega, by simp [creaseKind]⟩
  · rintro ⟨hk,hkind⟩
    have h : k = 0 ∨ k%2 = 1 := by
      by_contra h
      simp [creaseKind,h] at hkind
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨k/2, by omega, by omega⟩

-- Proves that the pattern has n-1 mountains and n+1 valleys, satisfying Maekawa's
-- count.
theorem mountain_valley_counts (n : ℕ) (hn : 3 ≤ n) :
    (mountainIndices n).card = n-1 ∧
    (valleyIndices n).card = n+1 ∧
    (valleyIndices n).card - (mountainIndices n).card = 2 := by
  have hmi : Function.Injective (fun j : ℕ => 2*(j+1)) := by
    intro i j h
    change 2*(i+1) = 2*(j+1) at h
    omega
  have hvi : Function.Injective (fun j : ℕ => 2*j+1) := by
    intro i j h
    change 2*i+1 = 2*j+1 at h
    omega
  have hm : (mountainIndices n).card = n-1 := by
    unfold mountainIndices
    rw [Finset.card_image_of_injective _ hmi, Finset.card_range]
  have hz : 0 ∉ (Finset.range n).image (fun j : ℕ => 2*j+1) := by
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    change 2*j+1 = 0 at hj
    omega
  have hv : (valleyIndices n).card = n+1 := by
    unfold valleyIndices
    rw [Finset.card_insert_of_notMem hz, Finset.card_image_of_injective _ hvi,
      Finset.card_range]
  exact ⟨hm,hv,by omega⟩

-- Defines a representative fan-pair azimuth during late closing.
noncomputable def pairAngle (n j : ℕ) : ℝ :=
  (1-(3/4 : ℝ))*((2*j+1 : ℕ) : ℝ)*accordionAlpha n

-- Defines the signed approach coordinate comparing two fan pairs.
noncomputable def pairSignal (n i j : ℕ) : ℝ :=
  azimuthDet (pairAngle n i) (fanPairPoint (accordionAlpha n) (pairAngle n j) 1 1)

-- Shows that reversing the pair comparison reverses the sign of its signal.
theorem pairSignal_antisymm (n i j : ℕ) :
    pairSignal n i j = -pairSignal n j i := by
  simp only [pairSignal, fan_signed_coordinate]
  rw [show pairAngle n j-pairAngle n i = -(pairAngle n i-pairAngle n j) by ring,
    Real.sin_neg]
  ring

-- Establishes a positive approach signal for later fan pairs.
theorem pairSignal_positive (n : ℕ) (hn : 3 ≤ n) (i j : ℕ)
    (hij : i < j) (hj : j < n) : 0 < pairSignal n i j := by
  exact closing_pair_contact_sides n hn (3/4) (by norm_num) (by norm_num)
    i j hij hj 1 1 (by norm_num)

-- Characterizes positive pair signals by strict pair-index order.
theorem pairSignal_positive_iff (n : ℕ) (hn : 3 ≤ n) (i j : ℕ)
    (hi : i < n) (hj : j < n) : 0 < pairSignal n i j ↔ i < j := by
  constructor
  · intro h
    by_contra hnot
    have hle : j ≤ i := by omega
    rcases eq_or_lt_of_le hle with hEq | hLt
    · subst j
      have hanti := pairSignal_antisymm n i i
      linarith
    · have hrev := pairSignal_positive n hn j i hLt hi
      have hanti := pairSignal_antisymm n i j
      linarith
  · exact fun h => pairSignal_positive n hn i j h hj

-- Defines a representative signed approach coordinate for a panel within its pair.
noncomputable def withinPairSignal (n j r : ℕ) : ℝ :=
  azimuthDet (((2*j+1 : ℕ) : ℝ)*accordionAlpha n)
    (gatherPanel (accordionAlpha n) 0 (2*j+r) 1 1)

-- Shows that the two panels within each pair have opposite approach signs.
theorem withinPairSignal_sides (n : ℕ) (hn : 3 ≤ n) (j : ℕ) :
    withinPairSignal n j 0 < 0 ∧ 0 < withinPairSignal n j 1 := by
  obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
  simpa only [withinPairSignal, Nat.add_zero] using
    gathering_pair_contact_sides (accordionAlpha n) 0 j 1 1 ha ha'
      (by norm_num) (by positivity) (by norm_num)

-- Defines the proposed layer order using within-pair and between-pair arrival signals.
def ArrivalBelow (n i j : ℕ) : Prop :=
  if i/2 = j/2 then
    withinPairSignal n (i/2) (i%2) < 0 ∧
      0 < withinPairSignal n (j/2) (j%2)
  else 0 < pairSignal n (i/2) (j/2)

-- Proves that the arrival-based order agrees with numerical layer order on valid
-- indices.
theorem arrivalBelow_iff (n : ℕ) (hn : 3 ≤ n) (i j : ℕ)
    (hi : i < 2*n) (hj : j < 2*n) : ArrivalBelow n i j ↔ i < j := by
  by_cases hp : i/2 = j/2
  · obtain ⟨hi0,hi1⟩ := withinPairSignal_sides n hn (i/2)
    obtain ⟨hj0,hj1⟩ := withinPairSignal_sides n hn (j/2)
    have hir : i%2 = 0 ∨ i%2 = 1 := by omega
    have hjr : j%2 = 0 ∨ j%2 = 1 := by omega
    rcases hir with hir | hir <;> rcases hjr with hjr | hjr <;>
      simp [ArrivalBelow,hp,hir,hjr,hj0,hj1,
        not_lt_of_ge hj0.le,not_lt_of_ge hj1.le] <;> omega
  · simp only [ArrivalBelow,hp,ite_false]
    rw [pairSignal_positive_iff n hn (i/2) (j/2) (by omega) (by omega)]
    omega

-- Proves transitivity of the arrival-based layer order.
theorem arrivalBelow_trans (n : ℕ) (hn : 3 ≤ n) (i j k : Fin (2*n))
    (hij : ArrivalBelow n i.val j.val) (hjk : ArrivalBelow n j.val k.val) :
    ArrivalBelow n i.val k.val := by
  apply (arrivalBelow_iff n hn i.val k.val i.isLt k.isLt).mpr
  exact lt_trans ((arrivalBelow_iff n hn i.val j.val i.isLt j.isLt).mp hij)
    ((arrivalBelow_iff n hn j.val k.val j.isLt k.isLt).mp hjk)

-- Returns the preceding cyclic layer, wrapping the closing seam to the top layer.
def previousLayer (n k : ℕ) : ℕ := if k = 0 then 2*n-1 else k-1

-- Defines a valley using the arrival order and the preceding panel's normal direction.
def ValleyFromArrival (n k : ℕ) : Prop :=
  (ArrivalBelow n (previousLayer n k) k ∧
    0 < finalNormalZ (accordionAlpha n) (previousLayer n k)) ∨
  (ArrivalBelow n k (previousLayer n k) ∧
    finalNormalZ (accordionAlpha n) (previousLayer n k) < 0)

-- Shows that the final normal component is positive exactly for even panels.
theorem normal_positive_iff_even (n : ℕ) (hn : 3 ≤ n) (k : ℕ) :
    0 < finalNormalZ (accordionAlpha n) k ↔ k%2 = 0 := by
  obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
  rcases Nat.even_or_odd' k with ⟨j,rfl | rfl⟩
  · have h := (midpoint_gap_front (accordionAlpha n) j ha ha').1
    have hm : (2*j)%2 = 0 := by omega
    simp [h,hm]
  · have h := (midpoint_gap_front (accordionAlpha n) j ha ha').2
    simp [not_lt_of_ge h.le]

-- Shows that the final normal component is negative exactly for odd panels.
theorem normal_negative_iff_odd (n : ℕ) (hn : 3 ≤ n) (k : ℕ) :
    finalNormalZ (accordionAlpha n) k < 0 ↔ k%2 = 1 := by
  obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
  rcases Nat.even_or_odd' k with ⟨j,rfl | rfl⟩
  · have h := (midpoint_gap_front (accordionAlpha n) j ha ha').1
    simp [not_lt_of_ge h.le]
  · have h := (midpoint_gap_front (accordionAlpha n) j ha ha').2
    have hm : (2*j+1)%2 = 1 := by omega
    simp [h,hm]

-- Proves that the arrival-derived valley classification agrees with the prescribed
-- crease labels.
theorem crease_type_from_arrival (n : ℕ) (hn : 3 ≤ n) (k : ℕ)
    (hk : k < 2*n) : ValleyFromArrival n k ↔ creaseKind k = .valley := by
  have hp : previousLayer n k < 2*n := by
    by_cases h : k = 0
    · simp only [previousLayer, ite_eq_left h]
      omega
    · simp only [previousLayer, ite_eq_right h]
      omega
  have hbelow := arrivalBelow_iff n hn (previousLayer n k) k hp hk
  have habove := arrivalBelow_iff n hn k (previousLayer n k) hk hp
  have hpos := normal_positive_iff_even n hn (previousLayer n k)
  have hneg := normal_negative_iff_odd n hn (previousLayer n k)
  have hkind : creaseKind k = .valley ↔ k = 0 ∨ k%2 = 1 := by
    by_cases h : k = 0 ∨ k%2 = 1 <;> simp [creaseKind,h]
  simp only [ValleyFromArrival, hbelow, habove, hpos, hneg, hkind]
  by_cases h : k = 0
  · have hprev : previousLayer n k = 2*n-1 := by
      simp only [previousLayer, ite_eq_left h]
    simp only [hprev] at hp ⊢
    omega
  · have hprev : previousLayer n k = k-1 := by
      simp only [previousLayer, ite_eq_right h]
    simp only [hprev] at hp ⊢
    omega

-- Defines the next hole in the cyclic traversal, including the tied external closure.
def threadNext (n k : ℕ) : ℕ := (k+1) % (2*n)

-- Shows that the cyclic successor is always a valid hole index.
theorem threadNext_valid (n : ℕ) (hn : 3 ≤ n) (k : ℕ) :
    threadNext n k < 2*n := Nat.mod_lt _ (by omega)

-- Shows that an internal successor is the immediately following layer index.
theorem threadNext_internal (n k : ℕ) (hk : k+1 < 2*n) :
    threadNext n k = k+1 := Nat.mod_eq_of_lt hk

-- Shows that the last hole connects back to the first hole.
theorem threadNext_seam (n : ℕ) (hn : 3 ≤ n) :
    threadNext n (2*n-1) = 0 := by
  unfold threadNext
  rw [show 2*n-1+1 = 2*n by omega, Nat.mod_self]

-- Shows that no layer lies strictly between consecutive internal threading indices.
theorem thread_consecutive_gap (n : ℕ) (hn : 3 ≤ n) (k : ℕ)
    (hk : k+1 < 2*n) :
    ArrivalBelow n k (threadNext n k) ∧
    ¬ ∃ l : Fin (2*n), ArrivalBelow n k l.val ∧
      ArrivalBelow n l.val (threadNext n k) := by
  rw [threadNext_internal n k hk]
  constructor
  · exact (arrivalBelow_iff n hn k (k+1) (by omega) hk).mpr (by omega)
  · rintro ⟨l,h1,h2⟩
    have h1' := (arrivalBelow_iff n hn k l.val (by omega) l.isLt).mp h1
    have h2' := (arrivalBelow_iff n hn l.val (k+1) l.isLt hk).mp h2
    omega

-- Proves that all indexed material holes are distinct and align at one punch point.
theorem ordered_punch_traversal (n : ℕ) (hn : 3 ≤ n) (R u : ℝ)
    (hR : 0 < R) (hu0 : 0 < u) (hu1 : u < 1) :
    Function.Injective (fun i : Fin (2*n) => materialHole (accordionAlpha n) R u i.val) ∧
    (∀ i : Fin (2*n), foldedHole (accordionAlpha n) R u i.val =
      commonPunch (accordionAlpha n) R u) := by
  exact ⟨material_holes_index_injective n hn R u hR hu0 hu1,
    fun i => all_punch_holes_align (accordionAlpha n) R u i.val⟩

-- Defines the entry face of a hole as the opposite of its exit face.
noncomputable def entryFace (alpha : ℝ) (k : ℕ) : ℤ := -segmentFace alpha k

-- Expresses the segment face in terms of hole-index parity.
theorem segmentFace_parity (n : ℕ) (hn : 3 ≤ n) (k : ℕ) :
    segmentFace (accordionAlpha n) k = (if k%2 = 0 then 1 else -1) := by
  unfold segmentFace
  by_cases h : k%2 = 0
  · have hpos := (normal_positive_iff_even n hn k).mpr h
    simp [h,hpos]
  · have hneg : ¬ 0 < finalNormalZ (accordionAlpha n) k :=
      fun hp => h ((normal_positive_iff_even n hn k).mp hp)
    simp [h,hneg]

-- Shows that each cyclic successor changes parity, including at the seam.
theorem threadNext_changes_parity (n : ℕ) (hn : 3 ≤ n) (k : ℕ)
    (hk : k < 2*n) : threadNext n k % 2 = 1-k%2 := by
  by_cases h : k+1 < 2*n
  · rw [threadNext_internal n k h]
    omega
  · have he : k = 2*n-1 := by omega
    subst k
    rw [threadNext_seam n hn]
    omega

-- Shows that each exit face agrees with the next hole's entry face.
theorem threading_faces_match (n : ℕ) (hn : 3 ≤ n) (k : ℕ)
    (hk : k < 2*n) :
    segmentFace (accordionAlpha n) k = entryFace (accordionAlpha n) (threadNext n k) := by
  unfold entryFace
  rw [segmentFace_parity n hn, segmentFace_parity n hn,
    threadNext_changes_parity n hn k hk]
  have h : k%2 = 0 ∨ k%2 = 1 := by omega
  rcases h with h | h <;> norm_num [h]

/-! ## 18. Reverse the folding motion and transport the thread endpoints -/

-- Tracks a punched material point during the reverse closing stage.
noncomputable def unfoldFanHole (n : ℕ) (R u t : ℝ) (k : ℕ) : SpacePoint :=
  closePanel (accordionAlpha n) (1-t) k
    (punchCoefficients (accordionAlpha n) R u k).1
    (punchCoefficients (accordionAlpha n) R u k).2

-- Tracks a punched material point during the reverse gathering stage.
noncomputable def unfoldSheetHole (n : ℕ) (R u t : ℝ) (k : ℕ) : SpacePoint :=
  gatherPanel (accordionAlpha n) ((1-t)*(Real.pi/2)) k
    (punchCoefficients (accordionAlpha n) R u k).1
    (punchCoefficients (accordionAlpha n) R u k).2

-- Proves that punched material points move continuously during both unfolding stages.
theorem unfolding_hole_continuous (n : ℕ) (hn : 3 ≤ n) (R u : ℝ) (k : ℕ) :
    Continuous (fun t : ℝ => unfoldFanHole n R u t k) ∧
    Continuous (fun t : ℝ => unfoldSheetHole n R u t k) := by
  obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
  constructor
  · exact (closePanel_continuous (accordionAlpha n) k _ _).comp
      (show Continuous (fun t : ℝ => 1-t) by fun_prop)
  · exact (gatherPanel_continuous (accordionAlpha n) k _ _ ha ha').comp
      (show Continuous (fun t : ℝ => (1-t)*(Real.pi/2)) by fun_prop)

-- Identifies the starting unfolded-motion position with the common punch point.
theorem unfolding_hole_start (n : ℕ) (R u : ℝ) (k : ℕ) :
    unfoldFanHole n R u 0 k = commonPunch (accordionAlpha n) R u := by
  simpa only [unfoldFanHole,sub_zero,foldedHole] using
    all_punch_holes_align (accordionAlpha n) R u k

-- Shows that the reverse folding stages agree at their transition.
theorem unfolding_hole_join (n : ℕ) (R u : ℝ) (k : ℕ) :
    unfoldFanHole n R u 1 k = unfoldSheetHole n R u 0 k := by
  simpa only [unfoldFanHole,unfoldSheetHole,sub_self,sub_zero,one_mul] using
    (two_stages_join (accordionAlpha n) k
      (punchCoefficients (accordionAlpha n) R u k).1
      (punchCoefficients (accordionAlpha n) R u k).2).symm

-- Shows that an unfolded punched point reaches its designated string hole.
theorem unfolding_hole_finish (n : ℕ) (hn : 3 ≤ n) (R u : ℝ) (k : ℕ) :
    unfoldSheetHole n R u 1 k = toSheet (stringHole n R u k) := by
  simpa only [unfoldSheetHole,sub_self,zero_mul,materialHole] using
    materialHole_is_stringHole n hn R u k

-- Defines linear interpolation between two spatial points.
noncomputable def lerp3 (p q : SpacePoint) (s : ℝ) : SpacePoint :=
  ((1-s)*p.1+s*q.1, (1-s)*p.2.1+s*q.2.1, (1-s)*p.2.2+s*q.2.2)

-- Shows that spatial interpolation of embedded points equals embedded planar
-- interpolation.
theorem lerp3_toSheet (p q : PaperPoint) (s : ℝ) :
    lerp3 (toSheet p) (toSheet q) s = toSheet (lerp p q s) := by
  simp [lerp3,toSheet,lerp]

-- Defines a point on a straight final string segment between consecutive holes.
noncomputable def finalThreadPoint (n : ℕ) (R u : ℝ) (k : ℕ) (s : ℝ) : SpacePoint :=
  lerp3 (unfoldSheetHole n R u 1 k)
    (unfoldSheetHole n R u 1 (threadNext n k)) s

-- Identifies each final spatial string point with its planar string segment.
theorem unfolded_thread_exact (n : ℕ) (hn : 3 ≤ n) (R u : ℝ) (k : ℕ) (s : ℝ) :
    finalThreadPoint n R u k s =
      toSheet (lerp (stringHole n R u k) (stringHole n R u (threadNext n k)) s) := by
  unfold finalThreadPoint
  rw [unfolding_hole_finish n hn, unfolding_hole_finish n hn, lerp3_toSheet]

-- Characterizes the modeled planar string by the final spatial segments.
theorem unfolded_thread_set (n : ℕ) (hn : 3 ≤ n) (R u : ℝ) (x : PaperPoint) :
    OnString n R u x ↔ ∃ k : ℕ, k < 2*n ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      finalThreadPoint n R u k s = toSheet x := by
  constructor
  · rintro ⟨k,hk,s,hs0,hs1,rfl⟩
    exact ⟨k,hk,s,hs0,hs1,unfolded_thread_exact n hn R u k s⟩
  · rintro ⟨k,hk,s,hs0,hs1,h⟩
    rw [unfolded_thread_exact n hn] at h
    have hxy : lerp (stringHole n R u k) (stringHole n R u (threadNext n k)) s = x := by
      exact congrArg (fun p : SpacePoint => p.2) h
    exact ⟨k,hk,s,hs0,hs1,hxy.symm⟩

/-! ## 19. A material surface route for the slack thread

A straight thread on the final sheet crosses the shared crease at the
midpoint of its two holes. During unfolding it can bend at that material
point. Each half stays on its own rigid panel. These are surface traces
of an ideal thread, not a simulation of the passage of a finite string
through a finite hole. The outside seam is a virtual route for the optional tied segment.
-/

-- Defines the radial coordinate of the shared-crease waypoint between consecutive
-- holes.
noncomputable def threadCreaseRadius (alpha R u : ℝ) (k : ℕ) : ℝ :=
  if k%2 = 0 then R*Real.cos alpha
  else (1-u)*R + u*R*Real.cos alpha^2

-- Evaluates the closing panel map with cyclic sector indices.
noncomputable def cyclicClosePanel (n : ℕ) (t : ℝ) (i : ℕ) (a b : ℝ) : SpacePoint :=
  closePanel (accordionAlpha n) t (i % (2*n)) a b

-- Evaluates the gathering panel map with cyclic sector indices.
noncomputable def cyclicGatherPanel (n : ℕ) (beta : ℝ) (i : ℕ) (a b : ℝ) : SpacePoint :=
  gatherPanel (accordionAlpha n) beta (i % (2*n)) a b

-- Proves shared-crease agreement for cyclic closing panels, including the seam.
theorem cyclic_close_glue (n : ℕ) (hn : 3 ≤ n) (t : ℝ) (k : ℕ)
    (hk : k < 2*n) (b : ℝ) :
    cyclicClosePanel n t k 0 b = cyclicClosePanel n t (k+1) b 0 := by
  unfold cyclicClosePanel
  rw [Nat.mod_eq_of_lt hk]
  by_cases h : k+1 < 2*n
  · rw [Nat.mod_eq_of_lt h]
    exact closePanel_glues _ _ _ _
  · have he : k = 2*n-1 := by omega
    subst k
    rw [show 2*n-1+1 = 2*n by omega,Nat.mod_self]
    exact closePanel_seam n hn _ t b

-- Proves shared-crease agreement for cyclic gathering panels, including the seam.
theorem cyclic_gather_glue (n : ℕ) (hn : 3 ≤ n) (beta : ℝ) (k : ℕ)
    (hk : k < 2*n) (b : ℝ) :
    cyclicGatherPanel n beta k 0 b = cyclicGatherPanel n beta (k+1) b 0 := by
  unfold cyclicGatherPanel
  rw [Nat.mod_eq_of_lt hk]
  by_cases h : k+1 < 2*n
  · rw [Nat.mod_eq_of_lt h]
    exact gatherPanel_glues _ _ _ _
  · have he : k = 2*n-1 := by omega
    subst k
    rw [show 2*n-1+1 = 2*n by omega,Nat.mod_self]
    exact gatherPanel_seam n hn beta b

-- Defines the first half of a material surface route from a hole to its shared crease.
noncomputable def routeLeft (F : ℕ → ℝ → ℝ → SpacePoint)
    (alpha R u : ℝ) (k : ℕ) (s : ℝ) : SpacePoint :=
  F k ((1-s)*(punchCoefficients alpha R u k).1)
    ((1-s)*(punchCoefficients alpha R u k).2 + s*threadCreaseRadius alpha R u k)

-- Defines the second half of a material surface route from the shared crease to the
-- next hole.
noncomputable def routeRight (F : ℕ → ℝ → ℝ → SpacePoint)
    (alpha R u : ℝ) (k : ℕ) (s : ℝ) : SpacePoint :=
  F (k+1) ((1-s)*threadCreaseRadius alpha R u k +
    s*(punchCoefficients alpha R u (k+1)).1)
    (s*(punchCoefficients alpha R u (k+1)).2)

-- Shows that the route's outer endpoints are the two intended material holes.
theorem route_endpoints (F : ℕ → ℝ → ℝ → SpacePoint)
    (alpha R u : ℝ) (k : ℕ) :
    routeLeft F alpha R u k 0 = F k (punchCoefficients alpha R u k).1
      (punchCoefficients alpha R u k).2 ∧
    routeRight F alpha R u k 1 = F (k+1) (punchCoefficients alpha R u (k+1)).1
      (punchCoefficients alpha R u (k+1)).2 := by
  simp [routeLeft,routeRight]

-- Shows that both route halves meet at the shared crease when panels are glued.
theorem route_joins_on_crease (F : ℕ → ℝ → ℝ → SpacePoint)
    (alpha R u : ℝ) (k : ℕ)
    (hglue : ∀ i b, F i 0 b = F (i+1) b 0) :
    routeLeft F alpha R u k 1 = routeRight F alpha R u k 0 := by
  simpa [routeLeft,routeRight] using hglue k (threadCreaseRadius alpha R u k)

-- Proves that the cyclic route halves remain joined during both unfolding stages.
theorem route_glued_during_unfolding (n : ℕ) (hn : 3 ≤ n) (R u t : ℝ) (k : ℕ)
    (hk : k < 2*n) :
    routeLeft (cyclicClosePanel n (1-t)) (accordionAlpha n) R u k 1 =
      routeRight (cyclicClosePanel n (1-t)) (accordionAlpha n) R u k 0 ∧
    routeLeft (cyclicGatherPanel n ((1-t)*(Real.pi/2))) (accordionAlpha n) R u k 1 =
      routeRight (cyclicGatherPanel n ((1-t)*(Real.pi/2))) (accordionAlpha n) R u k 0 := by
  constructor
  · simpa [routeLeft,routeRight] using
      cyclic_close_glue n hn (1-t) k hk (threadCreaseRadius (accordionAlpha n) R u k)
  · simpa [routeLeft,routeRight] using
      cyclic_gather_glue n hn ((1-t)*(Real.pi/2)) k hk (threadCreaseRadius (accordionAlpha n) R u k)

-- Shows that the shared-crease waypoint has nonnegative radial coordinate.
theorem threadCreaseRadius_nonnegative (alpha R u : ℝ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2)
    (hR : 0 < R) (hu0 : 0 < u) (hu1 : u < 1) (k : ℕ) :
    0 ≤ threadCreaseRadius alpha R u k := by
  have hc : 0 < Real.cos alpha :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ha'⟩
  unfold threadCreaseRadius
  split
  · exact mul_nonneg hR.le hc.le
  · exact add_nonneg (mul_nonneg (by linarith) hR.le)
      (mul_nonneg (mul_nonneg hu0.le hR.le) (sq_nonneg _))

-- Shows that both route halves use nonnegative sector coefficients under the stated
-- conditions.
theorem route_coefficients_nonnegative (alpha R u s : ℝ) (k : ℕ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2) (hR : 0 < R)
    (hu0 : 0 < u) (hu1 : u < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ (1-s)*(punchCoefficients alpha R u k).1 ∧
    0 ≤ (1-s)*(punchCoefficients alpha R u k).2 + s*threadCreaseRadius alpha R u k ∧
    0 ≤ (1-s)*threadCreaseRadius alpha R u k + s*(punchCoefficients alpha R u (k+1)).1 ∧
    0 ≤ s*(punchCoefficients alpha R u (k+1)).2 := by
  obtain ⟨hA,hB⟩ := punch_coefficients_positive alpha R u k ha ha' hR hu0 hu1
  obtain ⟨hC,hD⟩ := punch_coefficients_positive alpha R u (k+1) ha ha' hR hu0 hu1
  have hr := threadCreaseRadius_nonnegative alpha R u ha ha' hR hu0 hu1 k
  have hs : 0 ≤ 1-s := by linarith
  exact ⟨mul_nonneg hs hA.le, add_nonneg (mul_nonneg hs hB.le) (mul_nonneg hs0 hr),
    add_nonneg (mul_nonneg hs hr) (mul_nonneg hs0 hC.le), mul_nonneg hs0 hD.le⟩

-- Proves continuity of the two surface-route halves during unfolding.
theorem route_continuous (n : ℕ) (hn : 3 ≤ n) (R u s : ℝ) (k : ℕ) :
    Continuous (fun t : ℝ => routeLeft (cyclicClosePanel n (1-t))
      (accordionAlpha n) R u k s) ∧
    Continuous (fun t : ℝ => routeRight (cyclicClosePanel n (1-t))
      (accordionAlpha n) R u k s) ∧
    Continuous (fun t : ℝ => routeLeft (cyclicGatherPanel n ((1-t)*(Real.pi/2)))
      (accordionAlpha n) R u k s) ∧
    Continuous (fun t : ℝ => routeRight (cyclicGatherPanel n ((1-t)*(Real.pi/2)))
      (accordionAlpha n) R u k s) := by
  obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
  unfold routeLeft routeRight cyclicClosePanel cyclicGatherPanel
  exact ⟨(closePanel_continuous _ (k % (2*n)) _ _).comp (by fun_prop),
    (closePanel_continuous _ ((k+1) % (2*n)) _ _).comp (by fun_prop),
    (gatherPanel_continuous _ (k % (2*n)) _ _ ha ha').comp (by fun_prop),
    (gatherPanel_continuous _ ((k+1) % (2*n)) _ _ ha ha').comp (by fun_prop)⟩

-- Shows that both route halves agree at the transition between unfolding stages.
theorem route_stages_join (n : ℕ) (R u s : ℝ) (k : ℕ) :
    routeLeft (cyclicClosePanel n 0) (accordionAlpha n) R u k s =
      routeLeft (cyclicGatherPanel n (Real.pi/2)) (accordionAlpha n) R u k s ∧
    routeRight (cyclicClosePanel n 0) (accordionAlpha n) R u k s =
      routeRight (cyclicGatherPanel n (Real.pi/2)) (accordionAlpha n) R u k s := by
  unfold routeLeft routeRight cyclicClosePanel cyclicGatherPanel
  exact ⟨(two_stages_join _ (k % (2*n)) _ _).symm,(two_stages_join _ ((k+1) % (2*n)) _ _).symm⟩

-- Shows that interpolating material coordinates commutes with the affine panel map.
theorem panelPoint_lerp3 (v w : SpacePoint) (a b c d s : ℝ) :
    panelPoint v w ((1-s)*a+s*c) ((1-s)*b+s*d) =
      lerp3 (panelPoint v w a b) (panelPoint v w c d) s := by
  simp only [panelPoint,lerp3,Prod.mk.injEq]
  constructor
  · ring
  · constructor <;> ring

-- Combines nested spatial interpolations into a single affine parameter.
theorem lerp3_lerp3 (p q : SpacePoint) (a b s : ℝ) :
    lerp3 (lerp3 p q a) (lerp3 p q b) s = lerp3 p q ((1-s)*a+s*b) := by
  simp only [lerp3,Prod.mk.injEq]
  constructor
  · ring
  · constructor <;> ring

-- Shows that spatial interpolation at zero gives the first endpoint.
theorem lerp3_zero (p q : SpacePoint) : lerp3 p q 0 = p := by
  rcases p with ⟨x,y,z⟩
  simp [lerp3]

-- Shows that spatial interpolation at one gives the second endpoint.
theorem lerp3_one (p q : SpacePoint) : lerp3 p q 1 = q := by
  rcases q with ⟨x,y,z⟩
  simp [lerp3]

-- Proves that the shared-crease waypoint is the midpoint of the final hole-to-hole
-- chord.
theorem thread_waypoint_midpoint (alpha R u : ℝ) (k : ℕ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2) :
    gatherPanel alpha 0 k 0 (threadCreaseRadius alpha R u k) =
      lerp3 (materialHole alpha R u k) (materialHole alpha R u (k+1)) (1/2) := by
  have hleft : (k : ℝ)*alpha = ((k+1 : ℕ) : ℝ)*alpha-alpha := by
    push_cast; ring
  have hright : ((k+1+1 : ℕ) : ℝ)*alpha = ((k+1 : ℕ) : ℝ)*alpha+alpha := by
    push_cast; ring
  unfold materialHole
  rw [gatherPanel_start _ _ _ _ ha ha', gatherPanel_start _ _ _ _ ha ha',
    gatherPanel_start _ _ _ _ ha ha']
  -- Split parity so the coefficients of adjacent sectors are swapped.
  by_cases he : k%2 = 0
  · have ho : (k+1)%2 ≠ 0 := by omega
    simp only [punchCoefficients,threadCreaseRadius,ite_eq_left he,ite_eq_right ho]
    rw [hleft,hright]
    simp only [panelPoint,axialRay,lerp3,Real.cos_sub,Real.cos_add,
      Real.sin_sub,Real.sin_add,Prod.mk.injEq]
    constructor
    · ring
    · constructor <;> ring
  · have ho : (k+1)%2 = 0 := by omega
    simp only [punchCoefficients,threadCreaseRadius,ite_eq_right he,ite_eq_left ho]
    rw [hleft,hright]
    simp only [panelPoint,axialRay,lerp3,Real.cos_sub,Real.cos_add,
      Real.sin_sub,Real.sin_add,Prod.mk.injEq]
    constructor
    · ring
    · constructor <;> ring

-- Identifies the first surface-route half with the first half of the flat string
-- segment.
theorem route_flat_left (alpha R u s : ℝ) (k : ℕ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2) :
    routeLeft (gatherPanel alpha 0) alpha R u k s =
      lerp3 (materialHole alpha R u k) (materialHole alpha R u (k+1)) (s/2) := by
  have hmid := thread_waypoint_midpoint alpha R u k ha ha'
  have hroute : routeLeft (gatherPanel alpha 0) alpha R u k s =
      lerp3 (materialHole alpha R u k)
        (gatherPanel alpha 0 k 0 (threadCreaseRadius alpha R u k)) s := by
    unfold routeLeft materialHole gatherPanel
    simpa only [mul_zero,add_zero] using
      panelPoint_lerp3 (gatherRay alpha 0 k) (gatherRay alpha 0 (k+1))
        (punchCoefficients alpha R u k).1 (punchCoefficients alpha R u k).2
        0 (threadCreaseRadius alpha R u k) s
  rw [hroute,hmid]
  calc
    _ = lerp3 (lerp3 (materialHole alpha R u k) (materialHole alpha R u (k+1)) 0)
          (lerp3 (materialHole alpha R u k) (materialHole alpha R u (k+1)) (1/2)) s := by
        rw [lerp3_zero]
    _ = _ := by rw [lerp3_lerp3]; congr 1 <;> ring

-- Identifies the second surface-route half with the second half of the flat string
-- segment.
theorem route_flat_right (alpha R u s : ℝ) (k : ℕ)
    (ha : 0 < alpha) (ha' : alpha < Real.pi/2) :
    routeRight (gatherPanel alpha 0) alpha R u k s =
      lerp3 (materialHole alpha R u k) (materialHole alpha R u (k+1)) ((1+s)/2) := by
  have hmid := thread_waypoint_midpoint alpha R u k ha ha'
  have hroute : routeRight (gatherPanel alpha 0) alpha R u k s =
      lerp3 (gatherPanel alpha 0 (k+1) (threadCreaseRadius alpha R u k) 0)
        (materialHole alpha R u (k+1)) s := by
    unfold routeRight materialHole gatherPanel
    simpa only [mul_zero,zero_add] using
      panelPoint_lerp3 (gatherRay alpha 0 (k+1)) (gatherRay alpha 0 (k+1+1))
        (threadCreaseRadius alpha R u k) 0 (punchCoefficients alpha R u (k+1)).1
        (punchCoefficients alpha R u (k+1)).2 s
  rw [hroute,← gatherPanel_glues alpha 0 k,hmid]
  calc
    _ = lerp3 (lerp3 (materialHole alpha R u k) (materialHole alpha R u (k+1)) (1/2))
          (lerp3 (materialHole alpha R u k) (materialHole alpha R u (k+1)) 1) s := by
        rw [lerp3_one]
    _ = _ := by rw [lerp3_lerp3]; congr 1 <;> ring

-- Shows that material-hole positions repeat after 2n indices.
theorem materialHole_period_extension (n : ℕ) (hn : 3 ≤ n) (R u : ℝ) (k : ℕ) :
    materialHole (accordionAlpha n) R u (k+2*n) = materialHole (accordionAlpha n) R u k := by
  have hp : (k+2*n)%2 = k%2 := by omega
  simp only [materialHole,punchCoefficients,hp]
  exact gatherPanel_period n hn 0 k _ _

-- Identifies the unreduced next hole with the cyclic successor.
theorem materialHole_next_extension (n : ℕ) (hn : 3 ≤ n) (R u : ℝ) (k : ℕ)
    (hk : k < 2*n) :
    materialHole (accordionAlpha n) R u (k+1) =
      materialHole (accordionAlpha n) R u (threadNext n k) := by
  by_cases h : k+1 < 2*n
  · rw [threadNext_internal n k h]
  · have he : k = 2*n-1 := by omega
    subst k
    rw [threadNext_seam n hn,show 2*n-1+1 = 0+2*n by omega,
      materialHole_period_extension n hn]

-- Shows that cyclic and ordinary gathering maps agree through the first full index
-- cycle.
theorem cyclicGather_eq_on_index (n : ℕ) (hn : 3 ≤ n) (beta : ℝ)
    (i : ℕ) (hi : i ≤ 2*n) (a b : ℝ) :
    cyclicGatherPanel n beta i a b = gatherPanel (accordionAlpha n) beta i a b := by
  unfold cyclicGatherPanel
  by_cases h : i < 2*n
  · rw [Nat.mod_eq_of_lt h]
  · have he : i = 2*n := by omega
    subst i
    rw [Nat.mod_self]
    have hp := gatherPanel_period n hn beta 0 a b
    simpa using hp.symm

-- Identifies both unfolded surface-route halves with the final straight string segment.
theorem surface_route_unfolded (n : ℕ) (hn : 3 ≤ n) (R u s : ℝ) (k : ℕ)
    (hk : k < 2*n) :
    routeLeft (gatherPanel (accordionAlpha n) 0) (accordionAlpha n) R u k s =
      finalThreadPoint n R u k (s/2) ∧
    routeRight (gatherPanel (accordionAlpha n) 0) (accordionAlpha n) R u k s =
      finalThreadPoint n R u k ((1+s)/2) := by
  obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
  constructor
  · rw [route_flat_left _ R u s k ha ha',materialHole_next_extension n hn R u k hk]
    simp [finalThreadPoint,unfoldSheetHole,materialHole]
  · rw [route_flat_right _ R u s k ha ha',materialHole_next_extension n hn R u k hk]
    simp [finalThreadPoint,unfoldSheetHole,materialHole]

-- Extends the unfolded route identification to cyclic panel maps, including the seam.
theorem cyclic_surface_route_unfolded (n : ℕ) (hn : 3 ≤ n) (R u s : ℝ) (k : ℕ)
    (hk : k < 2*n) :
    routeLeft (cyclicGatherPanel n 0) (accordionAlpha n) R u k s =
      finalThreadPoint n R u k (s/2) ∧
    routeRight (cyclicGatherPanel n 0) (accordionAlpha n) R u k s =
      finalThreadPoint n R u k ((1+s)/2) := by
  obtain ⟨hL,hR⟩ := surface_route_unfolded n hn R u s k hk
  constructor
  · unfold routeLeft at *
    rw [cyclicGather_eq_on_index n hn 0 k (by omega)]
    exact hL
  · unfold routeRight at *
    rw [cyclicGather_eq_on_index n hn 0 (k+1) (by omega)]
    exact hR

-- Collects the order, face and material surface-route properties of the modeled thread.
def OrderedThreadCertificate (n : ℕ) (R u : ℝ) : Prop :=
  (mountainIndices n).card = n-1 ∧
  (valleyIndices n).card = n+1 ∧
  (∀ k : ℕ, k < 2*n → (ValleyFromArrival n k ↔ creaseKind k = .valley)) ∧
  (∀ i j : ℕ, i < 2*n → j < 2*n → (ArrivalBelow n i j ↔ i < j)) ∧
  (∀ k : ℕ, k+1 < 2*n → ArrivalBelow n k (threadNext n k) ∧
    ¬ ∃ l : Fin (2*n), ArrivalBelow n k l.val ∧ ArrivalBelow n l.val (threadNext n k)) ∧
  (∀ k : ℕ, k < 2*n → segmentFace (accordionAlpha n) k =
    entryFace (accordionAlpha n) (threadNext n k)) ∧
  (∀ k : ℕ, unfoldFanHole n R u 0 k = commonPunch (accordionAlpha n) R u ∧
    unfoldFanHole n R u 1 k = unfoldSheetHole n R u 0 k ∧
    unfoldSheetHole n R u 1 k = toSheet (stringHole n R u k)) ∧
  (∀ t k, k < 2*n → routeLeft (cyclicClosePanel n (1-t)) (accordionAlpha n) R u k 1 =
    routeRight (cyclicClosePanel n (1-t)) (accordionAlpha n) R u k 0 ∧
    routeLeft (cyclicGatherPanel n ((1-t)*(Real.pi/2))) (accordionAlpha n) R u k 1 =
    routeRight (cyclicGatherPanel n ((1-t)*(Real.pi/2))) (accordionAlpha n) R u k 0) ∧
  (∀ s k, k < 2*n →
    routeLeft (cyclicGatherPanel n 0) (accordionAlpha n) R u k s =
      finalThreadPoint n R u k (s/2) ∧
    routeRight (cyclicGatherPanel n 0) (accordionAlpha n) R u k s =
      finalThreadPoint n R u k ((1+s)/2))

-- Establishes the ordered-thread certificate for the explicit construction.
theorem ordered_thread_certified (n : ℕ) (hn : 3 ≤ n) (R u : ℝ) :
    OrderedThreadCertificate n R u := by
  obtain ⟨hm,hv,_⟩ := mountain_valley_counts n hn
  refine ⟨hm,hv,?_,?_,?_,?_,?_,?_,?_⟩
  · exact crease_type_from_arrival n hn
  · exact arrivalBelow_iff n hn
  · exact thread_consecutive_gap n hn
  · exact threading_faces_match n hn
  · intro k
    exact ⟨unfolding_hole_start n R u k,unfolding_hole_join n R u k,
      unfolding_hole_finish n hn R u k⟩
  · exact route_glued_during_unfolding n hn R u
  · exact cyclic_surface_route_unfolded n hn R u

-- Combines the folded-state and ordered-thread certificates with arbitrary
-- approximation accuracy.
theorem theorem3_ordered_surface_thread (n : ℕ) (hn : 3 ≤ n) (R : ℝ) (hR : 0 < R)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      (creaseSet n).card = 2*n ∧
      FoldedStateCertificate n R u ∧ LayerArrivalCertificate n ∧
      OrderedThreadCertificate n R u ∧
      (∀ x, OnString n R u x → ∃ y, OnBoundary n R y ∧ paperSqDist x y ≤ ε) ∧
      (∀ y, OnBoundary n R y → ∃ x, OnString n R u x ∧ paperSqDist y x ≤ ε) := by
  obtain ⟨u,hu0,hu1,hcount,_,_,hfold,harrival,_,hnear,hcover,_,_⟩ :=
    theorem3_hole_punch_string n hn R hR ε hε
  exact ⟨u,hu0,hu1,hcount,hfold,harrival,ordered_thread_certified n hn R u,hnear,hcover⟩

-- Axiom dependencies of the principal results in this section.
#print axioms theorem3_ordered_surface_thread

end SequentialRadialFolding

/-! ## 20. Seam reopening and admissible inextensible folding

Intermediate fold angles need not be monotone. The closing seam becomes
locally flat at an interior time. The broader admissible-motion model
preserves material-curve lengths rather than requiring every chord to
remain rigid. The explicit rigid motion provides an existence witness;
continuous physical layer ordering and mechanical string insertion remain
outside the scope of this model.
-/

namespace SequentialRadialFolding

/-! ### 20.1. The actual reopening of the closing crease -/

-- Defines the angular separation of the first and last fan pairs during closing.
noncomputable def seamFanGap (n : ℕ) (t : ℝ) : ℝ :=
  (1-t) * (2*((n : ℝ)-1)) * accordionAlpha n

-- Defines the closing-stage time when the seam gap reaches π.
noncomputable def seamReopenTime (n : ℕ) : ℝ :=
  1 - (n : ℝ) / (2*((n : ℝ)-1))

-- Proves that the seam gap equals π at a time strictly inside the closing stage.
theorem seam_reopening_time (n : ℕ) (hn : 3 ≤ n) :
    0 < seamReopenTime n ∧ seamReopenTime n < 1 ∧
      seamFanGap n (seamReopenTime n) = Real.pi := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hd : 0 < 2*((n : ℝ)-1) := by linarith
  have hq0 : 0 < (n : ℝ)/(2*((n : ℝ)-1)) := div_pos hnpos hd
  have hq1 : (n : ℝ)/(2*((n : ℝ)-1)) < 1 :=
    (div_lt_iff₀ hd).2 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · unfold seamReopenTime
    linarith
  · unfold seamReopenTime
    linarith
  · unfold seamFanGap
    rw [show 1-seamReopenTime n = (n : ℝ)/(2*((n : ℝ)-1)) by
      unfold seamReopenTime
      ring]
    rw [div_mul_cancel₀ _ (ne_of_gt hd)]
    exact accordionAlpha_times_n n hn

-- Relates the seam gap to the azimuths of the first and last fan pairs.
theorem seam_gap_actual (n : ℕ) (hn : 3 ≤ n) (t : ℝ) :
    (1-t)*((2*(n-1)+1 : ℕ) : ℝ)*accordionAlpha n =
      (1-t)*((2*0+1 : ℕ) : ℝ)*accordionAlpha n + seamFanGap n t := by
  have hnat : 2*(n-1)+1+1 = 2*n := by omega
  have hreal : (((2*(n-1)+1 : ℕ) : ℝ) + 1) = 2*(n : ℝ) := by
    exact_mod_cast hnat
  have hlast : ((2*(n-1)+1 : ℕ) : ℝ) = 2*(n : ℝ)-1 := by linarith
  rw [hlast]
  unfold seamFanGap
  norm_num <;> ring

-- Shows that the seam gap starts between π and 2π and ends at zero.
theorem seam_gap_start_end (n : ℕ) (hn : 3 ≤ n) :
    Real.pi < seamFanGap n 0 ∧ seamFanGap n 0 < 2*Real.pi ∧
      seamFanGap n 1 = 0 := by
  obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
  have hturn := accordionAlpha_times_n n hn
  have hstart : seamFanGap n 0 = 2*Real.pi-2*accordionAlpha n := by
    unfold seamFanGap
    calc
      _ = 2*((n : ℝ)*accordionAlpha n)-2*accordionAlpha n := by ring
      _ = _ := by rw [hturn]
  refine ⟨?_,?_,?_⟩
  · rw [hstart]
    linarith
  · rw [hstart]
    linarith
  · simp [seamFanGap]

-- Identifies an even closing panel with its fan-pair coordinates.
theorem close_even_eq_pair (n : ℕ) (t : ℝ) (j : ℕ) (a b : ℝ) :
    closePanel (accordionAlpha n) t (2*j) a b = closingPair n t j a b := by
  have he : (2*j)%2 = 0 := by omega
  have ho : (2*j+1)%2 ≠ 0 := by omega
  simp only [closePanel,closeRay,he,ho,ite_true,ite_false,closingPair,fanPairPoint]

-- Identifies an odd closing panel with its fan pair after swapping material
-- coefficients.
theorem close_odd_eq_pair (n : ℕ) (t : ℝ) (j : ℕ) (a b : ℝ) :
    closePanel (accordionAlpha n) t (2*j+1) b a = closingPair n t j a b := by
  have ho : (2*j+1)%2 ≠ 0 := by omega
  have he : (2*j+1+1)%2 = 0 := by omega
  simp only [closePanel,closeRay,ho,he,ite_true,ite_false,closingPair,fanPairPoint]
  <;> simp only [panelPoint,add_comm]

-- Represents a time-indexed spatial placement of a sector's material coordinates.
abbrev RadialPanelMotion := ℝ → ℕ → ℝ → ℝ → SpacePoint

-- Defines local seam flatness by coplanar panels on opposite sides of a nondegenerate
-- shared ray.
def SeamLocallyFlat (n : ℕ) (C : RadialPanelMotion) (t : ℝ) : Prop :=
  ∃ v w : ℝ, 0 < v^2+w^2 ∧ ∀ a b : ℝ,
    C t 0 a b = (a+b*Real.cos (accordionAlpha n), b*v, b*w) ∧
    C t (2*n-1) b a = (a+b*Real.cos (accordionAlpha n), -(b*v), -(b*w))

-- Proves that the seam is geometrically flat at the specified reopening time.
theorem seam_geometrically_reopens (n : ℕ) (hn : 3 ≤ n) :
    SeamLocallyFlat n (closePanel (accordionAlpha n)) (seamReopenTime n) := by
  let t := seamReopenTime n
  let phi : ℝ := (1-t)*((2*0+1 : ℕ) : ℝ)*accordionAlpha n
  have hgap : seamFanGap n t = Real.pi := (seam_reopening_time n hn).2.2
  have hangle : (1-t)*((2*(n-1)+1 : ℕ) : ℝ)*accordionAlpha n = phi+Real.pi := by
    rw [seam_gap_actual n hn t,hgap]
  have hlast : 2*(n-1)+1 = 2*n-1 := by omega
  have hfirst (a b : ℝ) : closePanel (accordionAlpha n) t 0 a b =
      fanPairPoint (accordionAlpha n) phi a b := by
    exact close_even_eq_pair n t 0 a b
  have hlastPanel (a b : ℝ) : closePanel (accordionAlpha n) t (2*n-1) b a =
      fanPairPoint (accordionAlpha n) (phi+Real.pi) a b := by
    rw [← hlast,close_odd_eq_pair]
    unfold closingPair
    rw [hangle]
  obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
  have hs : 0 < Real.sin (accordionAlpha n) :=
    Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hr : (Real.sin (accordionAlpha n)*Real.cos phi)^2 +
      (Real.sin (accordionAlpha n)*Real.sin phi)^2 = Real.sin (accordionAlpha n)^2 := by
    calc
      _ = Real.sin (accordionAlpha n)^2*(Real.cos phi^2+Real.sin phi^2) := by ring
      _ = _ := by rw [trig_unit phi,mul_one]
  change SeamLocallyFlat n (closePanel (accordionAlpha n)) t
  refine ⟨Real.sin (accordionAlpha n)*Real.cos phi,
    Real.sin (accordionAlpha n)*Real.sin phi,?_,?_⟩
  · rw [hr]
    exact pow_pos hs 2
  · intro a b
    rw [hfirst a b,hlastPanel a b]
    constructor
    · simp [fanPairPoint,panelPoint,axialRay]
    · simp [fanPairPoint,panelPoint,axialRay,Real.cos_add_pi,Real.sin_add_pi,mul_neg]

-- Establishes the existence of a locally flat seam at an interior closing time.
theorem temporary_seam_reopening (n : ℕ) (hn : 3 ≤ n) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      SeamLocallyFlat n (closePanel (accordionAlpha n)) t := by
  obtain ⟨ht0,ht1,_⟩ := seam_reopening_time n hn
  exact ⟨seamReopenTime n,ht0,ht1,seam_geometrically_reopens n hn⟩

/-! ### 20.2. Generalizing rigid panels to inextensible material curves -/

-- Defines a finite monotone partition of a material curve's parameter interval.
def MaterialPartition (m : ℕ) (q : ℕ → ℝ) : Prop :=
  Monotone q ∧ q 0 = 0 ∧ q m = 1

-- Defines a continuous material curve contained in a sector's nonnegative coordinates.
def MaterialSectorCurve (gamma : ℝ → PaperPoint) : Prop :=
  ContinuousOn gamma (Set.Icc (0 : ℝ) 1) ∧
  ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ (gamma s).1 ∧ 0 ≤ (gamma s).2

-- Computes a polygonal length sum using the original sector metric.
noncomputable def materialCurveSum (alpha : ℝ) (gamma : ℝ → PaperPoint)
    (m : ℕ) (q : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, Real.sqrt (panelMetric alpha
    (gamma (q j)).1 (gamma (q j)).2 (gamma (q (j+1))).1 (gamma (q (j+1))).2)

-- Computes the polygonal length sum of the same curve after placement in space.
noncomputable def movedCurveSum (F : ℝ → ℝ → SpacePoint)
    (gamma : ℝ → PaperPoint) (m : ℕ) (q : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, Real.sqrt (spaceSqDist
    (F (gamma (q j)).1 (gamma (q j)).2)
    (F (gamma (q (j+1))).1 (gamma (q (j+1))).2))

-- Defines length preservation by equality of upper bounds of material and moved curve
-- sums.
def SectorInextensible (alpha : ℝ) (F : ℝ → ℝ → SpacePoint) : Prop :=
  ∀ gamma : ℝ → PaperPoint, MaterialSectorCurve gamma → ∀ B : ℝ,
    (∀ m q, MaterialPartition m q → movedCurveSum F gamma m q ≤ B) ↔
    (∀ m q, MaterialPartition m q → materialCurveSum alpha gamma m q ≤ B)

-- Proves that preserving all chord distances preserves each polygonal curve-length sum.
theorem rigid_sector_curve_sum (alpha : ℝ) (F : ℝ → ℝ → SpacePoint)
    (hmetric : ∀ a b c d : ℝ, spaceSqDist (F a b) (F c d) = panelMetric alpha a b c d)
    (gamma : ℝ → PaperPoint) (m : ℕ) (q : ℕ → ℝ) :
    movedCurveSum F gamma m q = materialCurveSum alpha gamma m q := by
  unfold movedCurveSum materialCurveSum
  apply Finset.sum_congr rfl
  intro j hj
  rw [hmetric]

-- Shows that rigid distance-preserving sector maps satisfy the inextensibility
-- definition.
theorem rigid_sector_is_inextensible (alpha : ℝ) (F : ℝ → ℝ → SpacePoint)
    (hmetric : ∀ a b c d : ℝ, spaceSqDist (F a b) (F c d) = panelMetric alpha a b c d) :
    SectorInextensible alpha F := by
  intro gamma hgamma B
  constructor
  · intro h m q hq
    rw [← rigid_sector_curve_sum alpha F hmetric gamma m q]
    exact h m q hq
  · intro h m q hq
    rw [rigid_sector_curve_sum alpha F hmetric gamma m q]
    exact h m q hq

-- Proves joint continuity in time and material coordinates from continuous bounding
-- rays.
theorem radial_panel_joint_continuous (v w : ℝ → SpacePoint)
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun p : ℝ × PaperPoint => panelPoint (v p.1) (w p.1) p.2.1 p.2.2) := by
  have hv' : Continuous (fun p : ℝ × PaperPoint => v p.1) := hv.comp continuous_fst
  have hw' : Continuous (fun p : ℝ × PaperPoint => w p.1) := hw.comp continuous_fst
  have ha : Continuous (fun p : ℝ × PaperPoint => p.2.1) := continuous_fst.comp continuous_snd
  have hb : Continuous (fun p : ℝ × PaperPoint => p.2.2) := continuous_snd.comp continuous_snd
  unfold panelPoint
  exact ((ha.mul hv'.fst).add (hb.mul hw'.fst)).prodMk
    (((ha.mul hv'.snd.fst).add (hb.mul hw'.snd.fst)).prodMk
      ((ha.mul hv'.snd.snd).add (hb.mul hw'.snd.snd)))

/-! ### 20.3. An admissible two-stage radial folding model -/

-- Specifies the endpoint, continuity, length, gluing, contact and arrival conditions
-- for a two-stage motion.
structure AdmissibleRadialMotion (n : ℕ) (G C : RadialPanelMotion) : Prop where
  gatherContinuous : ∀ i : ℕ, i < 2*n →
    Continuous (fun p : ℝ × PaperPoint => G p.1 i p.2.1 p.2.2)
  closeContinuous : ∀ i : ℕ, i < 2*n →
    Continuous (fun p : ℝ × PaperPoint => C p.1 i p.2.1 p.2.2)
  startFlat : ∀ i a b, G 0 i a b = gatherPanel (accordionAlpha n) 0 i a b
  stagesJoin : ∀ i a b, G (Real.pi/2) i a b = C 0 i a b
  finalStack : ∀ i a b, C 1 i a b = closePanel (accordionAlpha n) 1 i a b
  gatherLength : ∀ beta i, 0 ≤ beta → beta ≤ Real.pi/2 → i < 2*n →
    SectorInextensible (accordionAlpha n) (G beta i)
  closeLength : ∀ t i, 0 ≤ t → t ≤ 1 → i < 2*n →
    SectorInextensible (accordionAlpha n) (C t i)
  gatherGlue : ∀ beta i b, 0 ≤ beta → beta ≤ Real.pi/2 → i+1 < 2*n →
    G beta i 0 b = G beta (i+1) b 0
  closeGlue : ∀ t i b, 0 ≤ t → t ≤ 1 → i+1 < 2*n →
    C t i 0 b = C t (i+1) b 0
  gatherSeam : ∀ beta b, 0 ≤ beta → beta ≤ Real.pi/2 →
    G beta (2*n-1) 0 b = G beta 0 b 0
  closeSeam : ∀ t b, 0 ≤ t → t ≤ 1 → C t (2*n-1) 0 b = C t 0 b 0
  gatherNoNewContacts : ∀ beta, 0 ≤ beta → beta < Real.pi/2 →
    ∀ i j : Fin (2*n), ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      G beta i.val a b = G beta j.val c d → G 0 i.val a b = G 0 j.val c d
  closePaired : ∀ t j a b, 0 ≤ t → t ≤ 1 → j < n →
    C t (2*j) a b = C t (2*j+1) b a
  closeContacts : ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j : Fin n, ∀ a b c d : ℝ,
    0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    (C t (2*i.val) a b = C t (2*j.val) c d ↔
      a = c ∧ b = d ∧ (i = j ∨ b = 0 ∨ t = 1))
  gatherArrival : ∀ beta, 0 ≤ beta → beta < Real.pi/2 →
    ∀ j : ℕ, j < n → ∀ a b : ℝ, 0 < a →
    azimuthDet (((2*j+1 : ℕ) : ℝ)*accordionAlpha n) (G beta (2*j) a b) < 0 ∧
    0 < azimuthDet (((2*j+1 : ℕ) : ℝ)*accordionAlpha n) (G beta (2*j+1) b a)
  closeArrival : ∀ t, 1/2 ≤ t → t < 1 → ∀ i j : ℕ, i < j → j < n →
    ∀ a b : ℝ, 0 < b →
    0 < azimuthDet ((1-t)*((2*i+1 : ℕ) : ℝ)*accordionAlpha n) (C t (2*j) a b)

-- Proves that the explicit rigid gathering and closing motion satisfies the
-- admissibility conditions.
theorem existing_radial_motion_admissible (n : ℕ) (hn : 3 ≤ n) :
    AdmissibleRadialMotion n (gatherPanel (accordionAlpha n)) (closePanel (accordionAlpha n)) := by
  obtain ⟨ha,ha'⟩ := accordionAlpha_bounds n hn
  refine {
    gatherContinuous := ?_
    closeContinuous := ?_
    startFlat := ?_
    stagesJoin := ?_
    finalStack := ?_
    gatherLength := ?_
    closeLength := ?_
    gatherGlue := ?_
    closeGlue := ?_
    gatherSeam := ?_
    closeSeam := ?_
    gatherNoNewContacts := ?_
    closePaired := ?_
    closeContacts := ?_
    gatherArrival := ?_
    closeArrival := ?_ }
  · intro i hi
    exact radial_panel_joint_continuous _ _ (gatherRay_continuous _ i ha ha')
      (gatherRay_continuous _ (i+1) ha ha')
  · intro i hi
    exact radial_panel_joint_continuous _ _ (closeRay_continuous _ i)
      (closeRay_continuous _ (i+1))
  · intro i a b
    rfl
  · exact two_stages_join (accordionAlpha n)
  · intro i a b
    rfl
  · intro beta i hb0 hb1 hi
    apply rigid_sector_is_inextensible
    intro a b c d
    exact gatherPanel_metric _ beta i a b c d ha ha'
  · intro t i ht0 ht1 hi
    apply rigid_sector_is_inextensible
    intro a b c d
    exact closePanel_metric _ t i a b c d
  · intro beta i b hb0 hb1 hi
    exact gatherPanel_glues _ beta i b
  · intro t i b ht0 ht1 hi
    exact closePanel_glues _ t i b
  · intro beta b hb0 hb1
    exact gatherPanel_seam n hn beta b
  · intro t b ht0 ht1
    exact closePanel_seam n hn _ t b
  · exact gathering_no_new_contacts n hn
  · intro t j a b ht0 ht1 hj
    rw [close_even_eq_pair,close_odd_eq_pair]
  · intro t ht0 ht1 i j a b c d ha0 hb0 hc0 hd0
    rw [close_even_eq_pair,close_even_eq_pair]
    exact closingPair_contact_iff n hn t ht0 ht1 i j a b c d hb0 hd0
  · intro beta hb0 hb1 j hj a b ha0
    exact gathering_pair_contact_sides _ beta j a b ha ha' hb0 hb1 ha0
  · intro t ht0 ht1 i j hij hj a b hb
    rw [close_even_eq_pair]
    exact closing_pair_contact_sides n hn t ht0 ht1 i j hij hj a b hb

-- Establishes the existence of an admissible motion with temporary seam reopening.
theorem admissible_motion_with_reopening (n : ℕ) (hn : 3 ≤ n) :
    ∃ G C : RadialPanelMotion, AdmissibleRadialMotion n G C ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ SeamLocallyFlat n C t := by
  exact ⟨gatherPanel (accordionAlpha n), closePanel (accordionAlpha n),
    existing_radial_motion_admissible n hn, temporary_seam_reopening n hn⟩

/-! ### 20.4. Main theorem in the broader model -/

-- Combines the geometric and threading result with an admissible motion that permits
-- seam reopening.
theorem theorem3_admissible_reopening (n : ℕ) (hn : 3 ≤ n) (R : ℝ) (hR : 0 < R)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      (creaseSet n).card = 2*n ∧
      FoldedStateCertificate n R u ∧ LayerArrivalCertificate n ∧
      OrderedThreadCertificate n R u ∧
      (∀ x, OnString n R u x → ∃ y, OnBoundary n R y ∧ paperSqDist x y ≤ ε) ∧
      (∀ y, OnBoundary n R y → ∃ x, OnString n R u x ∧ paperSqDist y x ≤ ε) ∧
      AdmissibleRadialMotion n (gatherPanel (accordionAlpha n)) (closePanel (accordionAlpha n)) ∧
      (∃ t : ℝ, 0 < t ∧ t < 1 ∧
        SeamLocallyFlat n (closePanel (accordionAlpha n)) t) := by
  obtain ⟨u,hu0,hu1,hcount,hfold,harrival,hthread,hnear,hcover⟩ :=
    theorem3_ordered_surface_thread n hn R hR ε hε
  exact ⟨u,hu0,hu1,hcount,hfold,harrival,hthread,hnear,hcover,
    existing_radial_motion_admissible n hn,temporary_seam_reopening n hn⟩

-- Axiom dependencies of the principal results in this section.
#print axioms seam_geometrically_reopens
#print axioms rigid_sector_is_inextensible
#print axioms existing_radial_motion_admissible
#print axioms theorem3_admissible_reopening

end SequentialRadialFolding


/-!
## 21. Crease preparation independent of order and accordion collapse

Preparation is a combinatorial operation: mark a prescribed ray with its
prescribed final mountain/valley label. It is not a simulation of physically
making a permanent crease. Any permutation gives the same prepared pattern.
The existing admissible two-stage motion then folds that pattern.
-/
namespace SequentialRadialFolding

-- Collects the crease indices prepared after a given number of steps in a permutation.
def preparedIndices (n : ℕ) (order : Fin (2*n) ≃ Fin (2*n)) (s : ℕ) :
    Finset (Fin (2*n)) :=
  Finset.univ.filter (fun k => (order.symm k).val < s)

-- Characterizes prepared-index membership by position in the preparation permutation.
theorem preparedIndices_mem (n : ℕ) (order : Fin (2*n) ≃ Fin (2*n))
    (s : ℕ) (k : Fin (2*n)) :
    k ∈ preparedIndices n order s ↔ (order.symm k).val < s := by
  simp [preparedIndices]

-- Shows that no crease has been prepared at step zero.
theorem preparedIndices_empty (n : ℕ) (order : Fin (2*n) ≃ Fin (2*n)) :
    preparedIndices n order 0 = ∅ := by
  ext k
  simp [preparedIndices]

-- Shows that the prepared set only grows as preparation advances.
theorem preparedIndices_mono (n : ℕ) (order : Fin (2*n) ≃ Fin (2*n))
    (s t : ℕ) (hst : s ≤ t) :
    preparedIndices n order s ⊆ preparedIndices n order t := by
  intro k hk
  apply (preparedIndices_mem n order t k).mpr
  exact lt_of_lt_of_le ((preparedIndices_mem n order s k).mp hk) hst

-- Proves that the next crease has not already been prepared.
theorem preparation_next_is_new (n : ℕ) (order : Fin (2*n) ≃ Fin (2*n))
    (s : ℕ) (hs : s < 2*n) :
    order ⟨s, hs⟩ ∉ preparedIndices n order s := by
  rw [preparedIndices_mem, Equiv.symm_apply_apply]
  exact Nat.lt_irrefl s

-- Shows that a preparation step inserts exactly the next crease into the existing set.
theorem preparedIndices_step (n : ℕ) (order : Fin (2*n) ≃ Fin (2*n))
    (s : ℕ) (hs : s < 2*n) :
    preparedIndices n order (s+1) = insert (order ⟨s, hs⟩) (preparedIndices n order s) := by
  ext k
  have hrank : (order.symm k).val = s ↔ k = order ⟨s, hs⟩ := by
    constructor
    · intro h
      have he : order.symm k = (⟨s, hs⟩ : Fin (2*n)) := Fin.ext h
      calc
        k = order (order.symm k) := (order.apply_symm_apply k).symm
        _ = order ⟨s, hs⟩ := congrArg order he
    · intro h
      rw [h, Equiv.symm_apply_apply]
  rw [preparedIndices_mem, Finset.mem_insert, preparedIndices_mem, ← hrank]
  omega

-- Proves that all crease indices have been prepared after 2n steps.
theorem preparedIndices_complete (n : ℕ) (order : Fin (2*n) ≃ Fin (2*n)) :
    preparedIndices n order (2*n) = Finset.univ := by
  ext k
  rw [preparedIndices_mem]
  simp [(order.symm k).isLt]

-- Represents a radial crease direction together with its mountain or valley label.
abbrev LabeledCrease := PaperPoint × CreaseKind

-- Defines the complete prescribed set of labeled radial creases.
noncomputable def canonicalLabeledPattern (n : ℕ) : Finset LabeledCrease := by
  classical
  exact (Finset.univ : Finset (Fin (2*n))).image
    (fun k => (creaseUnit n k.val, creaseKind k.val))

-- Collects the labeled creases recorded by a given preparation step.
noncomputable def preparedLabeledPattern (n : ℕ)
    (order : Fin (2*n) ≃ Fin (2*n)) (s : ℕ) : Finset LabeledCrease := by
  classical
  exact (preparedIndices n order s).image
    (fun k => (creaseUnit n k.val, creaseKind k.val))

-- Proves that a complete preparation permutation yields the canonical labeled pattern.
theorem preparation_produces_pattern (n : ℕ)
    (order : Fin (2*n) ≃ Fin (2*n)) :
    preparedLabeledPattern n order (2*n) = canonicalLabeledPattern n := by
  classical
  unfold preparedLabeledPattern canonicalLabeledPattern
  rw [preparedIndices_complete]

-- Proves that any two complete abstract preparation orders yield the same labeled
-- pattern.
theorem preparation_order_independent (n : ℕ)
    (p q : Fin (2*n) ≃ Fin (2*n)) :
    preparedLabeledPattern n p (2*n) = preparedLabeledPattern n q (2*n) := by
  rw [preparation_produces_pattern, preparation_produces_pattern]

-- Proves that the complete labeled crease pattern contains exactly 2n elements.
theorem canonical_labeled_count (n : ℕ) (hn : 3 ≤ n) :
    (canonicalLabeledPattern n).card = 2*n := by
  classical
  have h : Function.Injective (fun k : Fin (2*n) =>
      (creaseUnit n k.val, creaseKind k.val)) := by
    intro i j hij
    exact creaseUnit_injective n hn (congrArg Prod.fst hij)
  unfold canonicalLabeledPattern
  rw [Finset.card_image_of_injective _ h] <;> simp

-- Collects the geometric conditions for collapsing the prepared labeled pattern into
-- the intended stack.
structure AccordionFromPattern (n : ℕ) (R : ℝ)
    (P : Finset LabeledCrease) : Prop where
  patternExact : P = canonicalLabeledPattern n
  patternCount : P.card = 2*n
  vertexCreases : ∀ j : ℕ, OnCrease n (2*j) (polyVertex n R j)
  midpointCreases : ∀ j : ℕ, OnCrease n (2*j+1)
    (lerp (polyVertex n R j) (polyVertex n R (j+1)) (1/2))
  mountainCount : (mountainIndices n).card = n-1
  valleyCount : (valleyIndices n).card = n+1
  maekawa : (valleyIndices n).card - (mountainIndices n).card = 2
  kawasaki : (∑ _j ∈ Finset.range n, accordionAlpha n) = Real.pi
  admissible : AdmissibleRadialMotion n
    (gatherPanel (accordionAlpha n)) (closePanel (accordionAlpha n))
  vertexAlignment : ∀ j : ℕ, j < n →
    closePanel (accordionAlpha n) 1 (2*j) R 0 = (R,0,0)
  commonWedge : ∀ j : ℕ, ∀ a b : ℝ,
    closePanel (accordionAlpha n) 1 (2*j) a b =
      (a+b*Real.cos (accordionAlpha n), b*Real.sin (accordionAlpha n), 0) ∧
    closePanel (accordionAlpha n) 1 (2*j+1) b a =
      (a+b*Real.cos (accordionAlpha n), b*Real.sin (accordionAlpha n), 0)
  layerOrder : ∀ i j : ℕ, i < 2*n → j < 2*n → (ArrivalBelow n i j ↔ i < j)
  correctLabels : ∀ k : ℕ, k < 2*n → (ValleyFromArrival n k ↔ creaseKind k = .valley)
  seamReopens : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    SeamLocallyFlat n (closePanel (accordionAlpha n)) t

-- Proves that every complete abstract preparation order admits the prescribed accordion
-- motion.
theorem accordion_from_prepared_pattern (n : ℕ) (hn : 3 ≤ n)
    (R : ℝ) (hR : 0 < R) (order : Fin (2*n) ≃ Fin (2*n)) :
    AccordionFromPattern n R (preparedLabeledPattern n order (2*n)) := by
  have hp := preparation_produces_pattern n order
  obtain ⟨hm,hv,hd⟩ := mountain_valley_counts n hn
  refine {
    patternExact := hp
    patternCount := ?_
    vertexCreases := vertex_on_crease n R hR
    midpointCreases := edge_midpoint_on_crease n hn R hR
    mountainCount := hm
    valleyCount := hv
    maekawa := hd
    kawasaki := kawasaki_alternating n hn
    admissible := existing_radial_motion_admissible n hn
    vertexAlignment := ?_
    commonWedge := ?_
    layerOrder := arrivalBelow_iff n hn
    correctLabels := crease_type_from_arrival n hn
    seamReopens := temporary_seam_reopening n hn }
  · rw [hp]
    exact canonical_labeled_count n hn
  · intro j hj
    exact (collapse_vertices_align (accordionAlpha n) R j).1
  · intro j a b
    have he : (2*j)%2 = 0 := by omega
    have ho : (2*j+1)%2 ≠ 0 := by omega
    constructor
    · rw [closePanel_final, ite_eq_left he]
    · rw [closePanel_final, ite_eq_right ho]

-- Establishes the idealized construction and approximation for any complete abstract
-- crease-preparation permutation.
theorem theorem3_any_preparation_order (n : ℕ) (hn : 3 ≤ n)
    (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε)
    (order : Fin (2*n) ≃ Fin (2*n)) :
    AccordionFromPattern n R (preparedLabeledPattern n order (2*n)) ∧
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      (creaseSet n).card = 2*n ∧
      FoldedStateCertificate n R u ∧ LayerArrivalCertificate n ∧
      OrderedThreadCertificate n R u ∧
      (∀ x, OnString n R u x → ∃ y, OnBoundary n R y ∧ paperSqDist x y ≤ ε) ∧
      (∀ y, OnBoundary n R y → ∃ x, OnString n R u x ∧ paperSqDist y x ≤ ε) ∧
      AdmissibleRadialMotion n (gatherPanel (accordionAlpha n)) (closePanel (accordionAlpha n)) ∧
      (∃ t : ℝ, 0 < t ∧ t < 1 ∧
        SeamLocallyFlat n (closePanel (accordionAlpha n)) t) := by
  exact ⟨accordion_from_prepared_pattern n hn R hR order,
    theorem3_admissible_reopening n hn R hR ε hε⟩

-- Axiom dependencies of the principal results in this section.
#print axioms preparedIndices_step
#print axioms preparation_order_independent
#print axioms accordion_from_prepared_pattern
#print axioms theorem3_any_preparation_order

end SequentialRadialFolding

/-! ## 22. Threading assumptions and geometric refinements

This section relates the threading assumptions to the canonical route,
links crease connections to the folded geometry, measures sector angles
from the crease directions, and extends punch and approximation results
to every admissible two-stage motion.
-/

namespace SequentialRadialFolding

/-! ### 22.1. Threading order under the successor assumptions

The thread follows the layer immediately above each internal hole and
closes externally after unfolding. These hypotheses force cyclic traversal.
-/

-- Assumes valid hole indices, immediate upward layer traversal and a tied external
-- closure.
structure ThreadingModel (n : ℕ) (next : ℕ → ℕ) : Prop where
  valid : ∀ k, k < 2*n → next k < 2*n
  -- From layer k the string goes to the layer directly above it.
  immediateSuccessor : ∀ k, k+1 < 2*n →
    ArrivalBelow n k (next k) ∧
    ¬ ∃ l : Fin (2*n), ArrivalBelow n k l.val ∧ ArrivalBelow n l.val (next k)
  -- The two ends are tied after unfolding.
  closesLoop : next (2*n-1) = 0

-- Proves that the threading assumptions force the canonical cyclic successor on valid
-- indices.
theorem threading_next_unique (n : ℕ) (hn : 3 ≤ n) (next : ℕ → ℕ)
    (hT : ThreadingModel n next) (k : ℕ) (hk : k < 2*n) :
    next k = threadNext n k := by
  by_cases hlast : k+1 < 2*n
  · obtain ⟨hb, hnone⟩ := hT.immediateSuccessor k hlast
    have hv := hT.valid k hk
    have hlt := (arrivalBelow_iff n hn k (next k) hk hv).mp hb
    rw [threadNext_internal n k hlast]
    by_contra hne
    exact hnone ⟨⟨k+1, hlast⟩,
      (arrivalBelow_iff n hn k (k+1) hk hlast).mpr (by omega),
      (arrivalBelow_iff n hn (k+1) (next k) hlast hv).mpr (by omega)⟩
  · have he : k = 2*n-1 := by omega
    subst he
    rw [threadNext_seam n hn]
    exact hT.closesLoop

-- Shows that the canonical cyclic successor satisfies the threading assumptions.
theorem threadNext_is_model (n : ℕ) (hn : 3 ≤ n) :
    ThreadingModel n (threadNext n) where
  valid := fun k _ => threadNext_valid n hn k
  immediateSuccessor := thread_consecutive_gap n hn
  closesLoop := threadNext_seam n hn

-- Defines a polygonal string route for a supplied successor function.
abbrev OnStringWith (n : ℕ) (R u : ℝ) (next : ℕ → ℕ) (x : PaperPoint) : Prop :=
  ∃ k : ℕ, k < 2*n ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
    x = lerp (stringHole n R u k) (stringHole n R u (next k)) s

-- Proves that every successor satisfying the threading model defines the canonical
-- string route.
theorem onStringWith_iff (n : ℕ) (hn : 3 ≤ n) (R u : ℝ) (next : ℕ → ℕ)
    (hT : ThreadingModel n next) (x : PaperPoint) :
    OnStringWith n R u next x ↔ OnString n R u x := by
  constructor
  · rintro ⟨k, hk, s, hs0, hs1, rfl⟩
    refine ⟨k, hk, s, hs0, hs1, ?_⟩
    rw [threading_next_unique n hn next hT k hk]
    rfl
  · rintro ⟨k, hk, s, hs0, hs1, rfl⟩
    refine ⟨k, hk, s, hs0, hs1, ?_⟩
    rw [threading_next_unique n hn next hT k hk]
    rfl

/-! ### 22.2. Crease connections and final stack geometry

The shared crease positions realize the discrete layer connections.
Creases on the same final ray satisfy the noninterleaving condition.
This is not a full continuous physical layer-ordering certificate.
-/

-- Relates the prescribed layer connections to the actual shared crease positions during
-- closing.
theorem crease_joins_layers (n : ℕ) (hn : 3 ≤ n) (t : ℝ) (k : ℕ)
    (hk : k < 2*n) (b : ℝ) :
    (k ≠ 0 → closePanel (accordionAlpha n) t (lowerLayer k) 0 b =
      closePanel (accordionAlpha n) t (upperLayer n k) b 0) ∧
    (k = 0 → closePanel (accordionAlpha n) t (upperLayer n k) 0 b =
      closePanel (accordionAlpha n) t (lowerLayer k) b 0) := by
  constructor
  · intro h
    obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
    simp only [lowerLayer, upperLayer, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_cancel]
    exact closePanel_glues _ t m b
  · intro h
    subst h
    simp only [lowerLayer, upperLayer, ite_true]
    exact closePanel_seam n hn _ t b

-- Identifies the two final crease rays according to crease-index parity.
theorem crease_final_position (alpha : ℝ) (k : ℕ) :
    closeRay alpha 1 k =
      if k % 2 = 0 then (1, 0, 0) else (Real.cos alpha, Real.sin alpha, 0) := by
  by_cases he : k % 2 = 0 <;> simp [closeRay, he, axialRay]

-- Defines the noninterleaving condition for crease connections on the same final ray.
def TacoTacoOK (n : ℕ) : Prop :=
  ∀ i j : ℕ, i < 2*n → j < 2*n → i % 2 = j % 2 →
    ¬ Interleaves (lowerLayer i) (upperLayer n i) (lowerLayer j) (upperLayer n j)

-- Proves that the prescribed stack connections satisfy the defined taco-taco condition.
theorem taco_taco_ok (n : ℕ) : TacoTacoOK n :=
  fun i j hi hj _ => stack_connections_do_not_interleave n i j hi hj

/-! ### 22.3. Kawasaki's condition from measured sector angles -/

-- Measures the angle between consecutive crease directions using their dot product.
noncomputable def sectorAngle (n k : ℕ) : ℝ :=
  Real.arccos ((creaseUnit n k).1 * (creaseUnit n (k+1)).1 +
    (creaseUnit n k).2 * (creaseUnit n (k+1)).2)

-- Proves that each measured sector angle equals π/n.
theorem sectorAngle_eq (n : ℕ) (hn : 3 ≤ n) (k : ℕ) :
    sectorAngle n k = accordionAlpha n := by
  obtain ⟨ha, ha'⟩ := accordionAlpha_bounds n hn
  have hdot : (creaseUnit n k).1 * (creaseUnit n (k+1)).1 +
      (creaseUnit n k).2 * (creaseUnit n (k+1)).2 =
      Real.cos ((k : ℝ)*accordionAlpha n - ((k+1 : ℕ) : ℝ)*accordionAlpha n) := by
    rw [Real.cos_sub]
    simp [creaseUnit, polarPoint]
  have hang : (k : ℝ)*accordionAlpha n - ((k+1 : ℕ) : ℝ)*accordionAlpha n =
      -accordionAlpha n := by
    push_cast
    ring
  rw [hang, Real.cos_neg] at hdot
  unfold sectorAngle
  rw [hdot]
  exact Real.arccos_cos ha.le (by linarith [Real.pi_pos])

-- Proves Kawasaki's alternating-angle condition using the measured sector angles.
theorem kawasaki_measured (n : ℕ) (hn : 3 ≤ n) :
    (∑ j ∈ Finset.range n, sectorAngle n (2*j)) = Real.pi ∧
    (∑ j ∈ Finset.range n, sectorAngle n (2*j+1)) = Real.pi := by
  constructor
  · rw [Finset.sum_congr rfl (fun j _ => sectorAngle_eq n hn (2*j))]
    exact kawasaki_alternating n hn
  · rw [Finset.sum_congr rfl (fun j _ => sectorAngle_eq n hn (2*j+1))]
    exact kawasaki_alternating n hn

/-! ### 22.4. Maekawa's condition from arrival-derived crease labels -/

-- Proves that the arrival-derived valley indices equal the prescribed valley set.
open Classical in
theorem maekawa_from_arrival (n : ℕ) (hn : 3 ≤ n) :
    ((Finset.range (2*n)).filter (fun k => ValleyFromArrival n k)) =
      valleyIndices n := by
  classical
  ext k
  rw [Finset.mem_filter, Finset.mem_range, valley_mem_iff n hn k]
  constructor
  · rintro ⟨hk, hv⟩
    exact ⟨hk, (crease_type_from_arrival n hn k hk).mp hv⟩
  · rintro ⟨hk, hv⟩
    exact ⟨hk, (crease_type_from_arrival n hn k hk).mpr hv⟩

/-! ### 22.5. Punch and approximation for any admissible motion

The punch preimages and two-sided string approximation depend on the
prescribed initial and final placements and the threading hypotheses.
-/

-- Characterizes the punch preimage in every panel for any admissible motion.
theorem admissible_punch_preimage (n : ℕ) (hn : 3 ≤ n) (R u : ℝ)
    (G C : RadialPanelMotion) (hM : AdmissibleRadialMotion n G C)
    (k : ℕ) (a b : ℝ) :
    C 1 k a b = commonPunch (accordionAlpha n) R u ↔
      a = (punchCoefficients (accordionAlpha n) R u k).1 ∧
      b = (punchCoefficients (accordionAlpha n) R u k).2 := by
  rw [hM.finalStack]
  exact punch_preimage_iff n hn R u k a b

-- Identifies the initial material punch points with the designated string holes for any
-- admissible motion.
theorem admissible_holes_on_sheet (n : ℕ) (hn : 3 ≤ n) (R u : ℝ)
    (G C : RadialPanelMotion) (hM : AdmissibleRadialMotion n G C) (k : ℕ) :
    G 0 k (punchCoefficients (accordionAlpha n) R u k).1
        (punchCoefficients (accordionAlpha n) R u k).2 =
      toSheet (stringHole n R u k) := by
  rw [hM.startFlat]
  exact materialHole_is_stringHole n hn R u k

-- Proves punch-preimage and two-sided approximation results for any admissible motion
-- under the threading assumptions.
theorem theorem3_every_admissible_motion (n : ℕ) (hn : 3 ≤ n)
    (R : ℝ) (ε : ℝ) (hε : 0 < ε)
    (G C : RadialPanelMotion) (hM : AdmissibleRadialMotion n G C)
    (next : ℕ → ℕ) (hT : ThreadingModel n next) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      (∀ k a b, C 1 k a b = commonPunch (accordionAlpha n) R u ↔
        a = (punchCoefficients (accordionAlpha n) R u k).1 ∧
        b = (punchCoefficients (accordionAlpha n) R u k).2) ∧
      (∀ k, G 0 k (punchCoefficients (accordionAlpha n) R u k).1
          (punchCoefficients (accordionAlpha n) R u k).2 =
        toSheet (stringHole n R u k)) ∧
      (∀ x, OnStringWith n R u next x →
        ∃ y, OnBoundary n R y ∧ paperSqDist x y ≤ ε) ∧
      (∀ y, OnBoundary n R y →
        ∃ x, OnStringWith n R u next x ∧ paperSqDist y x ≤ ε) := by
  obtain ⟨u, hu0, hu1, huR⟩ := exists_punch_offset R ε hε
  have herr := error_le_eps n R u ε hu0 hu1 huR
  refine ⟨u, hu0, hu1, admissible_punch_preimage n hn R u G C hM,
    admissible_holes_on_sheet n hn R u G C hM, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hd⟩ := string_near_boundary n hn R u hu0 hu1 x
      ((onStringWith_iff n hn R u next hT x).mp hx)
    exact ⟨y, hy, le_trans hd herr⟩
  · intro y hy
    obtain ⟨x, hx, hd⟩ := boundary_near_string n R u hu0 hu1 y hy
    exact ⟨x, (onStringWith_iff n hn R u next hT x).mpr hx, le_trans hd herr⟩

-- Axiom dependencies of the principal results in this section.
#print axioms threading_next_unique
#print axioms crease_joins_layers
#print axioms kawasaki_measured
#print axioms maekawa_from_arrival
#print axioms theorem3_every_admissible_motion

end SequentialRadialFolding
