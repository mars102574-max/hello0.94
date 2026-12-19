import Direct300.Schedule

namespace Direct300.S2304

def slice : Slice := ⟨8416864001, 8420345555, 26812642697, 26824287707, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217598 := by decide +kernel

def plan : Schedule 8416864001 8420345555 26812642697 26824287707 :=
  .leaf slice bounds.1

end Direct300.S2304
