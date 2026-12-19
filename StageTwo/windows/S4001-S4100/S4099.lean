import Direct300.Schedule

namespace Direct300.S4099

def slice : Slice := ⟨14578453135, 14581846021, 47715434623, 47727079633, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212056 := by decide +kernel

def plan : Schedule 14578453135 14581846021 47715434623 47727079633 :=
  .leaf slice bounds.1

end Direct300.S4099
