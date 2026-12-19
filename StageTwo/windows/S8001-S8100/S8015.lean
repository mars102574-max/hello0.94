import Direct300.Schedule

namespace Direct300.S8015

def slice : Slice := ⟨27649410675, 27652705470, 93313428820, 93325072771, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205925 := by decide +kernel

def plan : Schedule 27649410675 27652705470 93313428820 93325072771 :=
  .leaf slice bounds.1

end Direct300.S8015
