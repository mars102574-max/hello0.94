import Direct300.Schedule

namespace Direct300.S0182

def slice : Slice := ⟨752862368, 756796429, 2109044746, 2120693259, 11648513⟩

theorem bounds : slice.Valid ∧ slice.pages = 245879 := by decide +kernel

def plan : Schedule 752862368 756796429 2109044746 2120693259 :=
  .leaf slice bounds.1

end Direct300.S0182
