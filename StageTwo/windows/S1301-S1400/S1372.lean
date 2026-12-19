import Direct300.Schedule

namespace Direct300.S1372

def slice : Slice := ⟨5136642965, 5140208274, 15959493912, 15971138921, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222832 := by decide +kernel

def plan : Schedule 5136642965 5140208274 15959493912 15971138921 :=
  .leaf slice bounds.1

end Direct300.S1372
