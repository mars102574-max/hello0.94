import Direct300.Schedule

namespace Direct300.S8400

def slice : Slice := ⟨28916621830, 28919909990, 97796349341, 97807993293, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205510 := by decide +kernel

def plan : Schedule 28916621830 28919909990 97796349341 97807993293 :=
  .leaf slice bounds.1

end Direct300.S8400
