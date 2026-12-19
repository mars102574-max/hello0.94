import Direct300.Schedule

namespace Direct300.S8348

def slice : Slice := ⟨28745614338, 28748903374, 97190863974, 97202507925, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205565 := by decide +kernel

def plan : Schedule 28745614338 28748903374 97190863974 97202507925 :=
  .leaf slice bounds.1

end Direct300.S8348
