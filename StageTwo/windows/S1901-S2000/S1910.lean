import Direct300.Schedule

namespace Direct300.S1910

def slice : Slice := ⟨7039436090, 7042947496, 22224508982, 22236153992, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219463 := by decide +kernel

def plan : Schedule 7039436090 7042947496 22224508982 22236153992 :=
  .leaf slice bounds.1

end Direct300.S1910
