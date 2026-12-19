import Direct300.Schedule

namespace Direct300.S1309

def slice : Slice := ⟨4911781297, 4915354397, 15225858316, 15237503327, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223319 := by decide +kernel

def plan : Schedule 4911781297 4915354397 15225858316 15237503327 :=
  .leaf slice bounds.1

end Direct300.S1309
