import Direct300.Search

/-! A small standalone example. The last parameter 0 keeps the wider brackets
used for counting. The distributed slices refine target brackets with EM. -/
namespace Direct300.FirstUnit
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

def slice : Slice := ⟨16384,16385,17905,17906,1⟩
theorem bounds : slice.Valid ∧ slice.pages = 1 := by decide +kernel
def plan : Schedule 16384 16385 17905 17906 := .leaf slice bounds.1

direct300_window guard0 16364 16369 64 0
direct300_window guard1 16369 16374 64 0
direct300_window guard2 16374 16379 64 0
direct300_window guard3 16379 16384 64 0
direct300_window body   16384 16385 64 0
direct300_window guard4 16385 16390 64 0
direct300_window guard5 16390 16395 64 0
direct300_window guard6 16395 16400 64 0
direct300_window guard7 16400 16405 64 0

def leftGuard := (guard0.join guard1).join (guard2.join guard3)
def rightGuard := (guard4.join guard5).join (guard6.join guard7)
direct300_finish

theorem exact_count : Buthe.StageTwo.ZetaWindow.count (16384:ℝ) (16385:ℝ) = 1 := by
  simpa only [slice,Nat.cast_ofNat] using complete.2

#print axioms exact_count
end Direct300.FirstUnit
