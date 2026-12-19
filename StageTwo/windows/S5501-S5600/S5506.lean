import Direct300.Schedule

namespace Direct300.S5506

def slice : Slice := ⟨19319516339, 19322865195, 64098759764, 64110403712, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209304 := by decide +kernel

def plan : Schedule 19319516339 19322865195 64098759764 64110403712 :=
  .leaf slice bounds.1

end Direct300.S5506
