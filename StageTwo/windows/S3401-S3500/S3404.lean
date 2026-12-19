import Direct300.Schedule

namespace Direct300.S3404

def slice : Slice := ⟨12210944284, 12214365278, 39622153070, 39633798078, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213813 := by decide +kernel

def plan : Schedule 12210944284 12214365278 39622153070 39633798078 :=
  .leaf slice bounds.1

end Direct300.S3404
