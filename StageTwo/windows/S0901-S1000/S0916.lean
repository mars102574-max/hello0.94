import Direct300.Schedule

namespace Direct300.S0916

def slice : Slice := ⟨3497577122, 3501206375, 10652994680, 10664626648, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 226829 := by decide +kernel

def plan : Schedule 3497577122 3501206375 10652994680 10664626648 :=
  .leaf slice bounds.1

end Direct300.S0916
