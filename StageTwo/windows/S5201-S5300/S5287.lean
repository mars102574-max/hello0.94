import Direct300.Schedule

namespace Direct300.S5287

def slice : Slice := ⟨18585467361, 18588822165, 61548734841, 61560378790, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209676 := by decide +kernel

def plan : Schedule 18585467361 18588822165 61548734841 61560378790 :=
  .leaf slice bounds.1

end Direct300.S5287
