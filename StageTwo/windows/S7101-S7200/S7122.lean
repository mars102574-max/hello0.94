import Direct300.Schedule

namespace Direct300.S7122

def slice : Slice := ⟨24699799349, 24703110967, 82915382002, 82927025953, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206977 := by decide +kernel

def plan : Schedule 24699799349 24703110967 82915382002 82927025953 :=
  .leaf slice bounds.1

end Direct300.S7122
