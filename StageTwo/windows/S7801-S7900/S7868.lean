import Direct300.Schedule

namespace Direct300.S7868

def slice : Slice := ⟨27164882224, 27168179644, 91601768258, 91613412208, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206089 := by decide +kernel

def plan : Schedule 27164882224 27168179644 91601768258 91613412208 :=
  .leaf slice bounds.1

end Direct300.S7868
