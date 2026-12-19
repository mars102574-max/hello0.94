import Direct300.Schedule

namespace Direct300.S4617

def slice : Slice := ⟨16331200386, 16334575198, 53747288740, 53758932690, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210926 := by decide +kernel

def plan : Schedule 16331200386 16334575198 53747288740 53758932690 :=
  .leaf slice bounds.1

end Direct300.S4617
