import Direct300.Schedule

namespace Direct300.S9096

def slice : Slice := ⟨31201233145, 31204510106, 105900538127, 105912182078, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204811 := by decide +kernel

def plan : Schedule 31201233145 31204510106 105900538127 105912182078 :=
  .leaf slice bounds.1

end Direct300.S9096
