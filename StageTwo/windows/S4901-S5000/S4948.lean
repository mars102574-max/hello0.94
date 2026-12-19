import Direct300.Schedule

namespace Direct300.S4948

def slice : Slice := ⟨17446550201, 17449914760, 57601435995, 57613079943, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210285 := by decide +kernel

def plan : Schedule 17446550201 17449914760 57601435995 57613079943 :=
  .leaf slice bounds.1

end Direct300.S4948
