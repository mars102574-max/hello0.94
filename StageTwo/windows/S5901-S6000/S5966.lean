import Direct300.Schedule

namespace Direct300.S5966

def slice : Slice := ⟨20857266464, 20860603623, 69454976489, 69466620440, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208573 := by decide +kernel

def plan : Schedule 20857266464 20860603623 69454976489 69466620440 :=
  .leaf slice bounds.1

end Direct300.S5966
