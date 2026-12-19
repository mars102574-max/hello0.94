import Direct300.Schedule

namespace Direct300.S0493

def slice : Slice := ⟨1941850195, 1945588602, 5732671530, 5744303500, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 233651 := by decide +kernel

def plan : Schedule 1941850195 1945588602 5732671530 5744303500 :=
  .leaf slice bounds.1

end Direct300.S0493
