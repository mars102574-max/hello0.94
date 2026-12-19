import Direct300.Schedule

namespace Direct300.S2160

def slice : Slice := ⟨7914788168, 7918279938, 25135761341, 25147406348, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218236 := by decide +kernel

def plan : Schedule 7914788168 7918279938 25135761341 25147406348 :=
  .leaf slice bounds.1

end Direct300.S2160
