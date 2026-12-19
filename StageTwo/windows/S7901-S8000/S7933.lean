import Direct300.Schedule

namespace Direct300.S7933

def slice : Slice := ⟨27379177112, 27382473365, 92358624970, 92370268920, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206016 := by decide +kernel

def plan : Schedule 27379177112 27382473365 92358624970 92370268920 :=
  .leaf slice bounds.1

end Direct300.S7933
