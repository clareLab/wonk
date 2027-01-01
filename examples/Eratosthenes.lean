import Mathlib

structure World where
  circumferenceStadia : ℝ
  latSyeneDeg : ℝ
  latAlexandriaDeg : ℝ
  subsolarLatDeg : ℝ
  distanceStadia : ℝ
  zenithAlexandriaDeg : ℝ

structure Atoms (w : World) : Prop where
  obs_zenith : |w.zenithAlexandriaDeg - 36 / 5| ≤ 1 / 5
  obs_distance : |w.distanceStadia - 5000| ≤ 100
  asm_sphere_same_meridian :
    w.distanceStadia * 360 = w.circumferenceStadia * (w.latAlexandriaDeg - w.latSyeneDeg)
  asm_parallel_rays : w.zenithAlexandriaDeg = w.latAlexandriaDeg - w.subsolarLatDeg
  asm_sun_at_zenith_in_syene : w.subsolarLatDeg = w.latSyeneDeg

theorem circumference (w : World) (h : Atoms w) :
    238378 ≤ w.circumferenceStadia ∧ w.circumferenceStadia ≤ 262286 := by
  obtain ⟨o1, o2, a1, a2, a3⟩ := h
  rw [abs_le] at o1 o2
  have key : w.circumferenceStadia * w.zenithAlexandriaDeg = 360 * w.distanceStadia := by
    rw [a2, a3]
    linarith
  have hz1 : (7 : ℝ) ≤ w.zenithAlexandriaDeg := by linarith [o1.1]
  have hz2 : w.zenithAlexandriaDeg ≤ 37 / 5 := by linarith [o1.2]
  have ha1 : (4900 : ℝ) ≤ w.distanceStadia := by linarith [o2.1]
  have ha2 : w.distanceStadia ≤ 5100 := by linarith [o2.2]
  have hC : 0 < w.circumferenceStadia := by
    by_contra hneg
    rw [not_lt] at hneg
    have : w.circumferenceStadia * w.zenithAlexandriaDeg ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (by linarith)
    linarith
  have lo : w.circumferenceStadia * w.zenithAlexandriaDeg ≤ w.circumferenceStadia * (37 / 5) :=
    mul_le_mul_of_nonneg_left hz2 hC.le
  have hi : w.circumferenceStadia * 7 ≤ w.circumferenceStadia * w.zenithAlexandriaDeg :=
    mul_le_mul_of_nonneg_left hz1 hC.le
  constructor <;> linarith

theorem degree_length (w : World) (h : Atoms w) :
    662 ≤ w.circumferenceStadia / 360 ∧ w.circumferenceStadia / 360 ≤ 729 := by
  have := circumference w h
  constructor <;> linarith [this.1, this.2]

#print axioms circumference
#print axioms degree_length
