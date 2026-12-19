import Direct300.Schedule

namespace Direct300.S9025

def slice : Slice := ⟨30968529428, 30971807487, 105073817722, 105085461669, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204879 := by decide +kernel

def plan : Schedule 30968529428 30971807487 105073817722 105085461669 :=
  .leaf slice bounds.1

end Direct300.S9025
