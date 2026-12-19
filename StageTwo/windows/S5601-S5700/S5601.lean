import Direct300.Schedule

namespace Direct300.S5601

def slice : Slice := ⟨19637539774, 19640886130, 65204934956, 65216578907, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209148 := by decide +kernel

def plan : Schedule 19637539774 19640886130 65204934956 65216578907 :=
  .leaf slice bounds.1

end Direct300.S5601
