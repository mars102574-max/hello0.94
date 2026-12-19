import Direct300.Schedule

namespace Direct300.S9119

def slice : Slice := ⟨31276599344, 31279875950, 106168348967, 106179992915, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204788 := by decide +kernel

def plan : Schedule 31276599344 31279875950 106168348967 106179992915 :=
  .leaf slice bounds.1

end Direct300.S9119
