import Direct300.Schedule

namespace Direct300.S1242

def slice : Slice := ⟨4672088996, 4675670843, 14445642685, 14457287693, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 223866 := by decide +kernel

def plan : Schedule 4672088996 4675670843 14445642685 14457287693 :=
  .leaf slice bounds.1

end Direct300.S1242
