import Direct300.Schedule

namespace Direct300.S1691

def slice : Slice := ⟨6268323696, 6271854757, 19674251920, 19685896928, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220692 := by decide +kernel

def plan : Schedule 6268323696 6271854757 19674251920 19685896928 :=
  .leaf slice bounds.1

end Direct300.S1691
