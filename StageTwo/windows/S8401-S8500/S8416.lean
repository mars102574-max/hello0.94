import Direct300.Schedule

namespace Direct300.S8416

def slice : Slice := ⟨28969230364, 28972518255, 97982652531, 97994296482, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205494 := by decide +kernel

def plan : Schedule 28969230364 28972518255 97982652531 97994296482 :=
  .leaf slice bounds.1

end Direct300.S8416
