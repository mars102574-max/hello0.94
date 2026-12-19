import Direct300.Schedule

namespace Direct300.S9024

def slice : Slice := ⟨30965251352, 30968529428, 105062173771, 105073817722, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204880 := by decide +kernel

def plan : Schedule 30965251352 30968529428 105062173771 105073817722 :=
  .leaf slice bounds.1

end Direct300.S9024
