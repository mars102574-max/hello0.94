import Direct300.Schedule

namespace Direct300.S1169

def slice : Slice := ⟨4410343674, 4413931633, 13595882993, 13607514963, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224248 := by decide +kernel

def plan : Schedule 4410343674 4413931633 13595882993 13607514963 :=
  .leaf slice bounds.1

end Direct300.S1169
