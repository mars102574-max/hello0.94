import Direct300.Schedule

namespace Direct300.S1394

def slice : Slice := ⟨5215052072, 5218614752, 16215684117, 16227329126, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222668 := by decide +kernel

def plan : Schedule 5215052072 5218614752 16215684117 16227329126 :=
  .leaf slice bounds.1

end Direct300.S1394
