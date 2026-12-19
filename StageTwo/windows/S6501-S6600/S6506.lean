import Direct300.Schedule

namespace Direct300.S6506

def slice : Slice := ⟨22655898526, 22659223141, 75742709168, 75754353116, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207789 := by decide +kernel

def plan : Schedule 22655898526 22659223141 75742709168 75754353116 :=
  .leaf slice bounds.1

end Direct300.S6506
