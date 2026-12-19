import Direct300.Schedule

namespace Direct300.S8917

def slice : Slice := ⟨30614407070, 30617686820, 103816271184, 103827915134, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204985 := by decide +kernel

def plan : Schedule 30614407070 30617686820 103816271184 103827915134 :=
  .leaf slice bounds.1

end Direct300.S8917
