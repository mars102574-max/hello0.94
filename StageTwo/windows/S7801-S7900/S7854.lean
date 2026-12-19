import Direct300.Schedule

namespace Direct300.S7854

def slice : Slice := ⟨27118716449, 27122014122, 91438752966, 91450396916, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206105 := by decide +kernel

def plan : Schedule 27118716449 27122014122 91438752966 91450396916 :=
  .leaf slice bounds.1

end Direct300.S7854
