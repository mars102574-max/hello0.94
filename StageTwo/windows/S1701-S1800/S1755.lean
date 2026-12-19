import Direct300.Schedule

namespace Direct300.S1755

def slice : Slice := ⟨6494120731, 6497645774, 20419532520, 20431177531, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220316 := by decide +kernel

def plan : Schedule 6494120731 6497645774 20419532520 20431177531 :=
  .leaf slice bounds.1

end Direct300.S1755
