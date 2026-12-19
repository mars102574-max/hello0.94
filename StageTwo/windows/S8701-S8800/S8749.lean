import Direct300.Schedule

namespace Direct300.S8749

def slice : Slice := ⟨30063183983, 30066466406, 101860087686, 101871731636, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205152 := by decide +kernel

def plan : Schedule 30063183983 30066466406 101860087686 101871731636 :=
  .leaf slice bounds.1

end Direct300.S8749
