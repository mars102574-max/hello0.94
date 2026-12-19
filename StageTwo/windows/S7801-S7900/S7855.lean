import Direct300.Schedule

namespace Direct300.S7855

def slice : Slice := ⟨27122014122, 27125311777, 91450396916, 91462040867, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206104 := by decide +kernel

def plan : Schedule 27122014122 27125311777 91450396916 91462040867 :=
  .leaf slice bounds.1

end Direct300.S7855
