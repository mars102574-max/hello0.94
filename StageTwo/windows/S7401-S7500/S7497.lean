import Direct300.Schedule

namespace Direct300.S7497

def slice : Slice := ⟨25940272848, 25943577137, 87281863030, 87293506978, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206519 := by decide +kernel

def plan : Schedule 25940272848 25943577137 87281863030 87293506978 :=
  .leaf slice bounds.1

end Direct300.S7497
