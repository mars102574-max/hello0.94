import Direct300.Schedule

namespace Direct300.S8919

def slice : Slice := ⟨30620966554, 30624246272, 103839559084, 103851203034, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204983 := by decide +kernel

def plan : Schedule 30620966554 30624246272 103839559084 103851203034 :=
  .leaf slice bounds.1

end Direct300.S8919
