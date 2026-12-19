import Direct300.Schedule

namespace Direct300.S1991

def slice : Slice := ⟨7323591777, 7327096529, 23167754746, 23179399756, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219047 := by decide +kernel

def plan : Schedule 7323591777 7327096529 23167754746 23179399756 :=
  .leaf slice bounds.1

end Direct300.S1991
