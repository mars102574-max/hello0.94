import Direct300.Schedule

namespace Direct300.S1583

def slice : Slice := ⟨5886390594, 5889932397, 18416590902, 18428235910, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221363 := by decide +kernel

def plan : Schedule 5886390594 5889932397 18416590902 18428235910 :=
  .leaf slice bounds.1

end Direct300.S1583
