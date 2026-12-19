import Direct300.Schedule

namespace Direct300.S1690

def slice : Slice := ⟨6264792538, 6268323696, 19662606908, 19674251920, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 220698 := by decide +kernel

def plan : Schedule 6264792538 6268323696 19662606908 19674251920 :=
  .leaf slice bounds.1

end Direct300.S1690
