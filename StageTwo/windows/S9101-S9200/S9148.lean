import Direct300.Schedule

namespace Direct300.S9148

def slice : Slice := ⟨31371614700, 31374890862, 106506023498, 106517667449, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204761 := by decide +kernel

def plan : Schedule 31371614700 31374890862 106506023498 106517667449 :=
  .leaf slice bounds.1

end Direct300.S9148
