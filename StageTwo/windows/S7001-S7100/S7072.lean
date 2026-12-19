import Direct300.Schedule

namespace Direct300.S7072

def slice : Slice := ⟨24534192769, 24537505396, 82333184531, 82344828482, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207040 := by decide +kernel

def plan : Schedule 24534192769 24537505396 82333184531 82344828482 :=
  .leaf slice bounds.1

end Direct300.S7072
