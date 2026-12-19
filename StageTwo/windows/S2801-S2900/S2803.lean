import Direct300.Schedule

namespace Direct300.S2803

def slice : Slice := ⟨10146248438, 10149699313, 32623502405, 32635147412, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215680 := by decide +kernel

def plan : Schedule 10146248438 10149699313 32623502405 32635147412 :=
  .leaf slice bounds.1

end Direct300.S2803
