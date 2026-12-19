import Direct300.Schedule

namespace Direct300.S2923

def slice : Slice := ⟨10559964316, 10563408700, 34020903534, 34032548542, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215274 := by decide +kernel

def plan : Schedule 10559964316 10563408700 34020903534 34032548542 :=
  .leaf slice bounds.1

end Direct300.S2923
