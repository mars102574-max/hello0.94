import Direct300.Schedule

namespace Direct300.S1508

def slice : Slice := ⟨5620456200, 5624005945, 17543215192, 17554860202, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221860 := by decide +kernel

def plan : Schedule 5620456200 5624005945 17543215192 17554860202 :=
  .leaf slice bounds.1

end Direct300.S1508
