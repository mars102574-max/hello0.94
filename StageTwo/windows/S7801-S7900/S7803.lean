import Direct300.Schedule

namespace Direct300.S7803

def slice : Slice := ⟨26950511116, 26953809714, 90844911548, 90856555498, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206163 := by decide +kernel

def plan : Schedule 26950511116 26953809714 90844911548 90856555498 :=
  .leaf slice bounds.1

end Direct300.S7803
