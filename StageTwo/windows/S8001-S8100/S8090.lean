import Direct300.Schedule

namespace Direct300.S8090

def slice : Slice := ⟨27896471384, 27899764860, 94186725026, 94198368977, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205843 := by decide +kernel

def plan : Schedule 27896471384 27899764860 94186725026 94198368977 :=
  .leaf slice bounds.1

end Direct300.S8090
