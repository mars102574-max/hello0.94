import Direct300.Schedule

namespace Direct300.S1241

def slice : Slice := ⟨4668507014, 4672088996, 14433997675, 14445642685, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223874 := by decide +kernel

def plan : Schedule 4668507014 4672088996 14433997675 14445642685 :=
  .leaf slice bounds.1

end Direct300.S1241
