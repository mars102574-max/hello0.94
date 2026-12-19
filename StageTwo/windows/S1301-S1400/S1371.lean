import Direct300.Schedule

namespace Direct300.S1371

def slice : Slice := ⟨5133077535, 5136642965, 15947848900, 15959493912, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 222840 := by decide +kernel

def plan : Schedule 5133077535 5136642965 15947848900 15959493912 :=
  .leaf slice bounds.1

end Direct300.S1371
