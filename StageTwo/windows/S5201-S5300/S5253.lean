import Direct300.Schedule

namespace Direct300.S5253

def slice : Slice := ⟨18471387467, 18474743218, 61152840564, 61164484512, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209735 := by decide +kernel

def plan : Schedule 18471387467 18474743218 61152840564 61164484512 :=
  .leaf slice bounds.1

end Direct300.S5253
