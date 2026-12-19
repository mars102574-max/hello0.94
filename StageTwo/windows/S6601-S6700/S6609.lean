import Direct300.Schedule

namespace Direct300.S6609

def slice : Slice := ⟨22998218103, 23001540455, 76942035956, 76953679907, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207647 := by decide +kernel

def plan : Schedule 22998218103 23001540455 76942035956 76953679907 :=
  .leaf slice bounds.1

end Direct300.S6609
