import Direct300.Search

/-! First unit at the same fixed settings as the production slices. -/
namespace Direct300.FirstUnit
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

def slice : Slice := ⟨16384,16385,17905,17906,1⟩
theorem bounds : slice.Valid ∧ slice.pages = 1 := by decide +kernel
def plan : Schedule 16384 16385 17905 17906 := .leaf slice bounds.1

direct300_slice 16384 16385 17905 17906

theorem exact_count : Buthe.StageTwo.ZetaWindow.count (16384:ℝ) (16385:ℝ) = 1 := by
  simpa only [slice,Nat.cast_ofNat] using complete.2

#print axioms exact_count
end Direct300.FirstUnit
