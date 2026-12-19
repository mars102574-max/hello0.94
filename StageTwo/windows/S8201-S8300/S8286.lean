import Direct300.Schedule

namespace Direct300.S8286

def slice : Slice := ⟨28541660973, 28544951062, 96468939111, 96480583060, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205631 := by decide +kernel

def plan : Schedule 28541660973 28544951062 96468939111 96480583060 :=
  .leaf slice bounds.1

end Direct300.S8286
