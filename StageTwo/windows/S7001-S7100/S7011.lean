import Direct300.Schedule

namespace Direct300.S7011

def slice : Slice := ⟨24332084139, 24335398007, 81622903618, 81634547568, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207117 := by decide +kernel

def plan : Schedule 24332084139 24335398007 81622903618 81634547568 :=
  .leaf slice bounds.1

end Direct300.S7011
