import Direct300.Schedule

namespace Direct300.S4893

def slice : Slice := ⟨17261453291, 17264819502, 56961018774, 56972662725, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210389 := by decide +kernel

def plan : Schedule 17261453291 17264819502 56961018774 56972662725 :=
  .leaf slice bounds.1

end Direct300.S4893
